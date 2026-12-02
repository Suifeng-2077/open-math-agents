import OMAStatements.S_oeis_a259762

/-!
Jon E. Schoenfield's product-order universality conjecture (OEIS A259762)
fails at eight points. The integer tuple (318,186,148,127,122,118,115,109)
has 36 distinct pair products, yet seven of its comparisons already require
maximum at least 318. Schoenfield's extremal recurrence gives a candidate
maximum 307. The certified inequality argument only needs its upper bound.
-/


namespace k1
private abbrev I := Fin 8
private def core (x : I → ℕ) : Prop :=
  x 5*x 5<x 4*x 6 ∧ x 2*x 2<x 1*x 5 ∧ x 4*x 4<x 3*x 5 ∧
  x 3*x 3<x 2*x 7 ∧ x 1*x 1<x 0*x 7 ∧ x 6*x 6<x 4*x 7 ∧ x 3*x 7<x 5*x 5

private def k2 (n : ℕ) := Nat.sqrt (n-1)
private lemma k3 {k a b A B : ℕ} (h : k*k < a*b) (ha : a ≤ A) (hb : b ≤ B) :
    k ≤ k2 (A*B) :=
  Nat.le_sqrt.mpr (Nat.le_sub_one_of_lt (h.trans_le (Nat.mul_le_mul ha hb)))

private def k4 (l h L H : ℕ) : Bool := Id.run do
  if l+1 ≥ H then return true
  let b := k2 (317*h)
  let c := k2 (b*H)
  let d := min (k2 (c*h)) ((H*H-1)/l)
  let e := k2 (d*H)
  let g := k2 (e*h)
  return decide (e*g ≤ L*L ∨ g ≤ l ∨ e ≤ L)

private theorem k5 {x : I → ℕ} (_hp : ∀ i, 0 < x i) (dec : StrictAnti x)
    (top : x 0 ≤ 317) (hc : core x) {l h L H : ℕ}
    (hl : 0 < l) (a1 : l ≤ x 7) (a2 : x 7 ≤ h) (a3 : L ≤ x 5) (a4 : x 5 ≤ H) :
    k4 l h L H = false := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7⟩ := hc
  have z1 := dec (show (5:I)<6 by decide)
  have z2 := dec (show (6:I)<7 by decide)
  have bl := k3 s5 top a2
  have cl := k3 s2 bl a4
  have dl := k3 s4 cl a2
  have dr : x 3 ≤ (H*H-1)/l := (Nat.le_div_iff_mul_le hl).mpr
    (Nat.le_sub_one_of_lt (((Nat.mul_le_mul_left (x 3) a1).trans_lt s7).trans_le
      (Nat.mul_le_mul a4 a4)))
  have el := k3 s3 (le_min dl dr) a4
  have gl := k3 s6 el a2
  have hw := (Nat.mul_le_mul a3 a3).trans_lt (s1.trans_le (Nat.mul_le_mul el gl))
  have impossible : ¬ l+1 ≥ H := by omega
  simp only [k4, Id.run, impossible, if_false, pure, Pure.pure, decide_eq_false_iff_not]
  have z3 := dec (show (4:I)<5 by decide)
  omega

private def k6 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, l,h,L,H => k4 l h L H
  | n+1,l,h,L,H =>
    if k4 l h L H then true
    else if h-l > H-L then
      let m := (l+h)/2
      k6 n l m L H && k6 n (m+1) h L H
    else
      let m := (L+H)/2
      k6 n l h L m && k6 n l h (m+1) H

private theorem k7 {x : I → ℕ} (hp : ∀ i, 0<x i) (dec : StrictAnti x)
    (top : x 0 ≤ 317) (hc : core x) (n l h L H : ℕ)
    (hl : 0 < l) (a1 : l ≤ x 7) (a2 : x 7 ≤ h) (a3 : L ≤ x 5) (a4 : x 5 ≤ H) :
    k6 n l h L H = false := by
  induction n generalizing l h L H with
  | zero => exact k5 hp dec top hc hl a1 a2 a3 a4
  | succ n ih =>
    simp only [k6, k5 hp dec top hc hl a1 a2 a3 a4, Bool.false_eq_true, if_false]
    split
    · by_cases e : x 7 ≤ (l+h)/2
      · simp [ih _ _ _ _ hl a1 e a3 a4]
      · simp [ih _ _ _ _ (by omega : 0 < (l+h)/2+1) (by omega : (l+h)/2+1 ≤ x 7) a2 a3 a4]
    · by_cases e : x 5 ≤ (L+H)/2
      · simp [ih _ _ _ _ hl a1 a2 a3 e]
      · simp [ih _ _ _ _ hl a1 a2 (by omega : (L+H)/2+1 ≤ x 5) a4]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem k8 : k6 20 1 317 1 317 = true := by decide +kernel

theorem k9 (x : Fin 8 → ℕ) (hpos : ∀ i, 0 < x i) (hdec : StrictAnti x)
    (htop : x 0 ≤ 317)
    (c1 : x 5*x 5 < x 4*x 6) (c2 : x 2*x 2 < x 1*x 5)
    (c3 : x 4*x 4 < x 3*x 5) (c4 : x 3*x 3 < x 2*x 7)
    (c5 : x 1*x 1 < x 0*x 7) (c6 : x 6*x 6 < x 4*x 7)
    (c7 : x 3*x 7 < x 5*x 5) : False := by
  have e := k7 hpos hdec htop ⟨c1,c2,c3,c4,c5,c6,c7⟩ 20 1 317 1 317
    (by decide) (hpos 7) ((hdec.antitone (show (0:I)≤7 by decide)).trans htop)
    (hpos 5) ((hdec.antitone (show (0:I)≤5 by decide)).trans htop)
  rw [k8] at e
  contradiction
theorem k10 (x : Fin 8 → ℕ) (hpos : ∀ i, 0 < x i) (hdec : StrictAnti x)
    (htop : x 0 ≤ 307)
    (c1 : x 5*x 5 < x 4*x 6) (c2 : x 2*x 2 < x 1*x 5)
    (c3 : x 4*x 4 < x 3*x 5) (c4 : x 3*x 3 < x 2*x 7)
    (c5 : x 1*x 1 < x 0*x 7) (c6 : x 6*x 6 < x 4*x 7)
    (c7 : x 3*x 7 < x 5*x 5) : False :=
  k9 x hpos hdec (htop.trans (by decide)) c1 c2 c3 c4 c5 c6 c7
end k1

namespace k1
open OMA.S_oeis_a259762
private def k11 : Fin 8 → ℕ := ![307, 187, 146, 129, 121, 117, 115, 114]
private def k12 : Fin 8 → ℕ := ![318, 186, 148, 127, 122, 118, 115, 109]
private def k13 (n : ℕ) : Fin 8 := ⟨(n-1)%8,Nat.mod_lt _ (by decide)⟩
private theorem k14 {i : ℕ} (hi : 1 ≤ i) (ei : i < 8) :
    k13 i < k13 (i+1) := by
  change (i-1)%8 < (i+1-1)%8
  omega
private theorem k15 {i : ℕ} (hi : 1 ≤ i) (ei : i ≤ 8) :
    (k13 i).val + 1 = i := by
  change (i-1)%8+1=i
  omega
theorem k16 : a 8 ≤ 307 := by
  apply Nat.sInf_le
  refine ⟨fun i => k11 (k13 i), ?_, ?_, rfl, ?_⟩
  · intro i hi ei
    exact (show ∀ x, 0 < k11 x by decide) _
  · intro i hi ei
    exact (show StrictAnti k11 by decide) (k14 hi ei)
  · intro j hj ej
    interval_cases j <;> decide
private def k17 (i : ℕ) : ℝ := k12 (k13 i)
private theorem k18 (i : ℕ) : 0 < k17 i := by unfold k17; exact_mod_cast (show ∀ a, 0 < k12 a by decide) (k13 i)
private theorem k19 {i : ℕ} (hi : 1 ≤ i) (ei : i < 8) : k17 (i+1) < k17 i := by
  unfold k17
  exact_mod_cast ((show StrictAnti k12 by decide) (k14 hi ei))
private theorem k20 : ∀ i j p q : Fin 8, i ≤ j → p ≤ q →
    k12 i * k12 j = k12 p * k12 q → i=p ∧ j=q := by decide
private theorem k21 (i j p q : ℕ) (hi : 1 ≤ i) (ij : i ≤ j) (hj : j ≤ 8)
    (hp : 1 ≤ p) (pq : p ≤ q) (hq : q ≤ 8) (eq : k17 i * k17 j = k17 p * k17 q) :
    i = p ∧ j = q := by
  unfold k17 at eq
  have he : k12 (k13 i) * k12 (k13 j) =
      k12 (k13 p) * k12 (k13 q) := by exact_mod_cast eq
  have h1 := k15 hi (by omega : i ≤ 8)
  have h2 := k15 (by omega : 1 ≤ j) hj
  have h3 := k15 hp (by omega : p ≤ 8)
  have h4 := k15 (by omega : 1 ≤ q) hq
  have e := k20 (k13 i) (k13 j) (k13 p) (k13 q)
    (show (k13 i).val ≤ (k13 j).val by omega)
    (show (k13 p).val ≤ (k13 q).val by omega) he
  rw [e.1] at h1
  rw [e.2] at h2
  omega
private def k22 := ∀ (x : Fin 8 → ℕ), (∀ i, 0 < x i) → StrictAnti x → x 0 ≤ 307 →
  x 5*x 5 < x 4*x 6 → x 2*x 2 < x 1*x 5 → x 4*x 4 < x 3*x 5 →
  x 3*x 3 < x 2*x 7 → x 1*x 1 < x 0*x 7 → x 6*x 6 < x 4*x 7 →
  x 3*x 7 < x 5*x 5 → False

theorem of_no_eight (k10' : k22) : ¬ (type_of% @OMA.S_oeis_a259762.main) := by
  intro h
  obtain ⟨m,hp,hd,ht,ho⟩ := h 8 (by decide) k17 (fun i _ _ => k18 i)
    (fun _ hi ei => k19 hi ei) k21
  let x (i : Fin 8) := m (i.val+1)
  have pos (i : Fin 8) : 0 < x i := hp _ (by omega) (by have := i.isLt; omega)
  have dec : StrictAnti x := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro i
    exact hd (i.val+1) (by omega) (by have := i.isLt; omega)
  have top : x 0 ≤ 307 := ht.trans_le k16
  apply k10' x pos dec top
  all_goals
    change m _ * m _ < m _ * m _
    exact_mod_cast ((ho _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp (by norm_num [k17,k12,k13]))
end k1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a259762.main) :=
  k1.of_no_eight k1.k10
