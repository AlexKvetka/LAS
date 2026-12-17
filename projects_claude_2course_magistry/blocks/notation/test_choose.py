from choose import Candidate, aggregate, candidates_from_scan, choose, inject_gold, nearest
from measure import ARMS, scan, score


def test_description_and_transitive_dependencies():
    candidates = [
        Candidate('z', 'ℝ', 1),
        Candidate('k', 'ℕ', 2),
        Candidate('y', 'ℝ', 3),
        Candidate('w', 'ℝ', 4),
        Candidate('x', 'Space d', 100),
        Candidate('d', 'Dimension N', 120),
        Candidate('N', 'Type*', 130),
        Candidate(None, 'NeZero d', 150),
        Candidate(None, 'NormedSpace ℝ (Space d)', 160),
        Candidate(None, 'NeZero k', 170),
    ]
    selected = choose(candidates, 'Let `x` be a point of the space.')
    different = choose(candidates, 'Let `w` be the scalar.')
    assert {'x', 'd', 'N'} <= {c.name for c in selected}
    assert Candidate(None, 'NeZero d', 150) in selected
    assert Candidate(None, 'NormedSpace ℝ (Space d)', 160) in selected
    assert Candidate('x', 'Space d', 100) not in different
    assert len(nearest(candidates, len(selected))) == len(selected)
    assert len(selected) < len(candidates)


def test_only_the_prefix_is_available_to_choose():
    prefix = """
namespace N
variable (d : ℕ)
lemma pre (x : Space d) (y : ℤ) : True := trivial
variable (y : ℝ)
"""
    original = prefix + """
theorem first (secret : ℤ) : True := trivial
variable (future : ℝ)
"""
    changed = prefix + """
lemma other (another : ℝ) :
    False := by
  exact outside
theorem later (after : Nat) : True := trivial
"""
    found = scan(original, 'N.first', locations=True)
    pool = candidates_from_scan(found)
    assert [c.pair for c in pool] == ARMS['variable+соседи'](found)
    assert [c.pair for c in pool] == [('x', 'Space d'), ('y', 'ℝ'), ('d', 'ℕ')]
    assert pool[1].distance < pool[0].distance
    changed_pool = candidates_from_scan(scan(changed, 'N.other', locations=True))
    assert pool == changed_pool
    assert choose(pool, 'The point `x`.') == choose(changed_pool, 'The point `x`.')


def test_evaluation_ignores_lean_type_and_counts_lost_tasks():
    tasks = [
        {'name': 'a', 'file': 'one', 'docstring': 'the number `x`', 'lean_type': 'p'},
        {'name': 'b', 'file': 'two', 'docstring': 'the number `z`', 'lean_type': 'q'},
    ]
    source = {'one': 'variable (x y z : ℤ)\ntheorem a : True := trivial', 'two': None}
    gold = {'a': [('x', 'ℤ')], 'b': [('z', 'ℤ')]}
    results, losses = aggregate(tasks, gold, source.get)
    tasks[0]['lean_type'] = 'not a type at all'
    assert aggregate(tasks, gold, source.get) == (results, losses)
    parsed, overall = results['после отбора']
    assert parsed['gold'] == 1 and overall['gold'] == 2
    assert parsed['имя+тип'] == overall['имя+тип'] == 1
    assert losses == {'нет файла': 1}
    assert results['контроль+ (подмешан эталон)'][1]['имя+тип'] == 2


def test_injection_covers_gold_with_multiplicity():
    gold = [(None, 'A.Class ℝ'), (None, 'Class ℝ')]
    seeded = inject_gold([(None, 'B.Class ℝ'), ('w', 'ℤ')], gold)
    result = score([(gold, seeded)])
    assert result['имя+тип'] == result['gold'] == 2
    assert result['predicted'] == 3
