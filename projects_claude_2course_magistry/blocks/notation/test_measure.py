from measure import latest, normal, scan, split_group

SOURCE = """
namespace A
variable {d : ℕ} [NeZero d]
section
variable (x : Space d)
end
/- variable (commented : ℕ) -/
lemma helper (y : ℝ) (h : 0 < y) : y = y := rfl
/-- doc -/
theorem B.target (secret : ℤ) : secret = secret := rfl
variable (after : ℕ)
end A
"""


def test_scope_and_no_leak():
    result = scan(SOURCE, 'A.B.target')
    assert [n for n, _ in result['variables']] == ['d', None]
    assert [n for n, _ in result['earlier']] == ['y', 'h']
    assert 'secret' not in str(result)


def test_missing_target():
    assert scan(SOURCE, 'A.nothing') is None


def test_groups_and_normal():
    assert split_group('(a b : ℂ)') == [('a', 'ℂ'), ('b', 'ℂ')]
    assert normal('A.B.Space d') == normal('Space  d')
    assert normal('Type*') == normal('Type u_1') == 'Type'
    assert latest([('x', 'ℕ'), ('x', 'ℝ')]) == [('x', 'ℝ')]
