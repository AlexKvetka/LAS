#!/usr/bin/env bash
set -eu
artifact_dir="$(cd "$(dirname "$0")" && pwd)"
cache_dir="$1"
build_dir="$2"
output_dir="$3"
export ELAN_HOME="$cache_dir/elan"
mathlib="$cache_dir/mathlib4"
lake="$ELAN_HOME/bin/lake"
lean="$ELAN_HOME/bin/lean"

test "$(git -C "$mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
mathlib_path="$(cd "$mathlib" && "$lake" env printenv LEAN_PATH)"
export LEAN_PATH="$build_dir:$mathlib_path"
mkdir -p "$output_dir"
(cd "$mathlib" && "$lean" --version) > "$output_dir/lean-version.txt"
for case_name in ArticleEnergy NegativeControl; do
    status=0
    (cd "$mathlib" && "$lean" "$artifact_dir/$case_name.lean") \
        > "$output_dir/$case_name.stdout" 2> "$output_dir/$case_name.stderr" || status=$?
    printf '%s\n' "$status" > "$output_dir/$case_name.exit"
done
test "$(cat "$output_dir/ArticleEnergy.exit")" = 0
grep -Fq 'article_energy_eq_23' "$output_dir/ArticleEnergy.stdout"
if grep -Fq 'sorryAx' "$output_dir/ArticleEnergy.stdout"; then exit 1; fi
test "$(cat "$output_dir/NegativeControl.exit")" = 1
grep -Fq 'ring failed, ring expressions not equal' "$output_dir/NegativeControl.stdout"
grep -Fq 'article_energy_wrong_sign' "$output_dir/NegativeControl.stdout"
grep -Fq 'sorryAx' "$output_dir/NegativeControl.stdout"
