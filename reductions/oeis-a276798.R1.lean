import OMAStatements.S_oeis_a276798

/-!
# Reduction R1 for oeis-a276798

Sloane 的 tribonacci queen 猜想 `3n - Y n = a (n-1)` 被拆成两个假设：

* `H1`：贪心序列 `Y` 的增量只取 2 或 3。
* `H2`：增量取 2 恰好发生在 trib 词取 2 的位置（错开 2 位）。

reduce 的依据：一旦增量的规律确定，主恒等式就只是求和（见 `sum_form`）。
`sum_form` 在本文件内完整证明，无未完成项。
-/

namespace OMA.R_oeis_a276798_R1

open OMA.S_oeis_a276798

/-- `a` 的递推：多算一项等于加上 trib 在该位是否取 2。 -/
lemma a_succ (j : Nat) : a (j+1) = a j + (if trib j = 2 then 1 else 0) := by
  unfold a
  rw [Finset.sum_range_succ]
  omega

/-- 求和引理：只要 `Y` 的增量由 trib 词控制，主恒等式自动成立。 -/
lemma sum_form (Y : Nat -> Nat) (hY1 : Y 1 = 2)
    (hstep : forall k, 2 <= k -> Y k = Y (k-1) + (if trib (k-2) = 2 then 2 else 3)) :
    forall n, 1 <= n -> 3 * n - Y n = a (n - 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have key : forall k : Nat, Y (k+1) + a k = 3 * (k+1) := by
    intro k
    induction k with
    | zero => simp [a, hY1]
    | succ j ih =>
      have hs : Y (j+2) = Y (j+1) + (if trib j = 2 then 2 else 3) := hstep (j+2) (by omega)
      have ha := a_succ j
      have e1 : j + 1 + 1 = j + 2 := by omega
      rw [e1, hs, ha]
      have hcd : (if trib j = 2 then 2 else 3) + (if trib j = 2 then 1 else 0) = 3 := by
        split <;> omega
      omega
  have hk := key k
  have harg : k + 1 - 1 = k := by omega
  simp only [harg]
  omega

/-- H1：贪心序列 `Y` 的增量只可能是 2 或 3。 -/
def H1 : Prop :=
  forall X Y : Nat -> Nat, IsGreedyPair X Y -> forall n : Nat, 2 <= n -> (Y n - Y (n-1)) ∈ ({2, 3} : Set Nat)

/-- H2：增量等于 2 恰好发生在 trib 词取 2 的位置（错开 2 位）。 -/
def H2 : Prop :=
  forall X Y : Nat -> Nat, IsGreedyPair X Y -> forall n : Nat, 2 <= n -> ((Y n - Y (n-1) = 2) ↔ trib (n-2) = 2)

/-- 主结论：H1 与 H2 合起来给出 Sloane 的恒等式。 -/
theorem main : H1 -> H2 -> forall X Y : Nat -> Nat, IsGreedyPair X Y ->
    forall n : Nat, 1 <= n -> 3 * n - Y n = a (n - 1) := by
  intro h1 h2 X Y hXY n hn
  apply sum_form Y hXY.2.2.1 _ n hn
  intro k hk
  have hd1 : (Y k - Y (k-1)) ∈ ({2, 3} : Set Nat) := h1 X Y hXY k hk
  have hd2 : (Y k - Y (k-1) = 2) ↔ (trib (k-2) = 2) := h2 X Y hXY k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd1
  have hne0 : Y k - Y (k-1) ≠ 0 := by omega
  have hle : Y (k-1) ≤ Y k := by
    by_contra hc
    have hlt : Y k < Y (k-1) := Nat.lt_of_not_le hc
    have hz : Y k - Y (k-1) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    omega
  have hsum : Y k = Y (k-1) + (Y k - Y (k-1)) := by
    have h := Nat.sub_add_cancel hle
    omega
  rw [hsum]
  by_cases h : trib (k-2) = 2
  · have hd : Y k - Y (k-1) = 2 := hd2.mpr h
    rw [hd, if_pos h]
  · have hd : Y k - Y (k-1) = 3 := by
      have h2' : Y k - Y (k-1) ≠ 2 := fun hc => h (hd2.mp hc)
      omega
    rw [hd, if_neg h]

end OMA.R_oeis_a276798_R1