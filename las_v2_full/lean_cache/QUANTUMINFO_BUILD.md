# QuantumInfo (SteinsLemma) на Kaggle — окружение test2 (LAS-019)

Ядро `[kaggle-user-3]/quantuminfo-build` (`quantuminfo_kernel/`), источник `lean-cache-build`.

## Измерено (`quantuminfo_out/out/stats.json`)
- восстановление кэша 150 с, `lake exe cache get` 20 с (rc 0)
- `lake build QuantumInfo.ResourceTheory.SteinsLemma`: rc 0, 3887 заданий, 768 с; повторный no-op rc 0
- самотест (`import QuantumInfo.ResourceTheory.SteinsLemma` + `example : 1+1=2 := rfl`): rc 0, вывод `1 + 1 = 2 : Prop`
- архив: `quantuminfo_pkg.tar.gz`, 43 049 101 байт, sha256 `41ffa340ef9059d8ee3331ff11ee45b4b95dd75fc8771441374d86de18a604f0`; всего 964 с
- первый запуск упал только на упаковке (порядок опций tar); сборка тогда заняла 928 с

## Использование
`kernel_sources`: `[kaggle-user-3]/lean-cache-build` и `[kaggle-user-3]/quantuminfo-build`. Распаковка: `restore()`, затем `tar -xzf /kaggle/input/notebooks/[kaggle-user-3]/quantuminfo-build/quantuminfo_pkg.tar.gz -C /`. Кандидаты: `lake env lean cand.lean` с `import QuantumInfo.ResourceTheory.SteinsLemma`.

## Не проверено
- распаковка архива в чистом контейнере (проверена только логика);
- ссылки на private-леммы (`Lemma6`, `LemmaS3_inf/sup`, `EquationS62/S88`): по имени снаружи недоступны, имя внутри вида `_private.<Module>.0.<Namespace>.Lemma6` — предположение. Публичны `Lemma7`, `Lemma7_gap`.
