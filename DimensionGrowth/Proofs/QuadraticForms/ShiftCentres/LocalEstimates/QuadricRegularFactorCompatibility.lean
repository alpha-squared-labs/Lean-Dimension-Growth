/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRadical
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! Count the compatible regular centres of the exceptional three-output
system with one common linear factor in the original two scalar variables. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def centre (t p : Vec k 3) (b r : k) := t+(r/(b+r)) • p
def spike (L : Vec k N →ₗ[k] Vec k 3) (v : Vec k N) (l : Dual k (Vec k 3)) (p : Vec k 3) (b r : k) : Prop :=
  b*r*(b+r) ≠ 0 ∧ l p ≠ 0 ∧ L v + ((b*r/(b+r)*l p) • p) = 0

omit [Fintype k] in
theorem compatibility (M : Mat k N) (B : Fin N → Poly k 3) (L : Vec k N →ₗ[k] Vec k 3)
    (l : Dual k (Vec k 3)) (kill : ∀ x, L (M *ᵥ x) = 0)
    (output : ∀ t, L (quadricZeroCentreOutputs B t) = l t • t)
    (d v : Vec k N) (t p : Vec k 3) (b r : k) (den : b+r ≠ 0)
    (hit : quadricCentreFrequency M B d v t p b r ∈ M.mulVecLin.range) :
    L v + (b+r) • (l (centre t p b r) • centre t p b r) + (b*r/(b+r)*l p) • p = 0 := by
  obtain ⟨x,hx⟩ := hit
  have z := (congrArg L hx).symm.trans (kill x)
  simp only [quadricCentreFrequency,map_add,map_smul,kill,smul_zero,add_zero,output] at z
  ext j
  have g := congrFun z j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at g
  simp only [centre,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  field_simp [den]
  linear_combination (b+r)*g

omit [Fintype k] in
private theorem regularPoint {l : Dual k (Vec k 3)} {z w : Vec k 3}
    (out : l z • z = l w • w) (nz : l w ≠ 0) : z = w ∨ z = -w := by
  have eq := congrArg l out
  simp only [map_smul,smul_eq_mul,←sq] at eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · exact Or.inl (smul_right_injective _ nz (h ▸ out))
  · right
    apply smul_right_injective (Vec k 3) nz
    change l w • z = l w • (-w)
    rw [smul_neg,←out,h,neg_smul,neg_neg]

theorem slice_card (M : Mat k N) (B : Fin N → Poly k 3) (L : Vec k N →ₗ[k] Vec k 3)
    (l : Dual k (Vec k 3)) (nl : l ≠ 0) (kill : ∀ x, L (M *ᵥ x) = 0)
    (output : ∀ t, L (quadricZeroCentreOutputs B t) = l t • t)
    (O : Set (Vec k 3)) (marked : ∀ t ∈ O, l t ≠ 0) (d v : Vec k N) (p : Vec k 3) (b r : k) :
    let S := Finset.univ.filter (fun t : Vec k 3 ↦ t ∈ O ∧ t+p ∈ O ∧ b*r*(b+r) ≠ 0 ∧
      quadricCentreCoefficient t p b r ≠ 0 ∧ quadricCentreFrequency M B d v t p b r ∈ M.mulVecLin.range)
    S.card ≤ 2 + if spike L v l p b r then (Fintype.card k)^2 else 0 := by
  intro S
  let Z (t : Vec k 3) := centre t p b r
  have zi : Function.Injective Z := fun _ _ eq ↦ add_right_cancel eq
  have data {t} (ht : t ∈ S) := (Finset.mem_filter.mp ht).2
  have level {t} (ht : t ∈ S) := compatibility M B L l kill output d v t p b r
    (right_ne_zero_of_mul (data ht).2.2.1) (data ht).2.2.2.2
  let R := S.filter (fun t ↦ l (Z t) ≠ 0)
  let P := S.filter (fun t ↦ l (Z t) = 0)
  have thin : R.card ≤ 2 := by
    rcases R.eq_empty_or_nonempty with h | ⟨w,hw⟩
    · simp [h]
    have ws := (Finset.mem_filter.mp hw).1
    have nw := (Finset.mem_filter.mp hw).2
    let translate := (r/(b+r)) • p
    have incl : R ⊆ {w,-Z w-translate} := by
      intro t ht
      have ts := (Finset.mem_filter.mp ht).1
      have same : l (Z t) • Z t = l (Z w) • Z w := by
        apply smul_right_injective (Vec k 3) (right_ne_zero_of_mul (data ws).2.2.1)
        apply add_left_cancel (a:=L v)
        exact add_right_cancel ((level ts).trans (level ws).symm)
      rcases regularPoint same nw with eq|eq
      · simp [zi eq]
      · have tEq : t = -Z w-translate := eq_sub_iff_add_eq.mpr eq
        simp [tEq]
    exact (Finset.card_le_card incl).trans Finset.card_le_two
  have plane : P.card ≤ if spike L v l p b r then (Fintype.card k)^2 else 0 := by
    by_cases h : spike L v l p b r
    · rw [ite_eq_left h]
      have incl : P.image Z ⊆ (Finset.univ.filter (fun x : Vec k 3 ↦ x ∈ l.ker)) := by
        intro x hx
        obtain ⟨t,hm,ev⟩ := Finset.mem_image.mp hx
        rw [←ev]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hm).2⟩
      rw [←Finset.card_image_of_injective P zi]
      apply (Finset.card_le_card incl).trans
      have rk := l.finrank_ker_add_one_of_ne_zero nl
      rw [finrank_fin_fun] at rk
      rw [←Fintype.card_subtype,Module.card_eq_pow_finrank (K:=k) (V:=l.ker),show finrank k l.ker = 2 by omega]
    · rw [ite_eq_right h]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ts,zero⟩ := Finset.mem_filter.mp ht
      have np : l p ≠ 0 := by
        intro lp
        apply marked t (data ts).1
        simpa [Z,centre,lp] using zero
      apply h
      refine ⟨(data ts).2.2.1,np,?_⟩
      have eq := level ts
      change l (centre t p b r)=0 at zero
      simpa only [zero,zero_smul,smul_zero,add_zero] using eq
  have cover : S ⊆ R ∪ P := by
    intro t ht; by_cases z : l (Z t)=0 <;> simp [R,P,ht,z]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le R P).trans (Nat.add_le_add thin plane))

theorem spike_unique (L : Vec k N →ₗ[k] Vec k 3) (l : Dual k (Vec k 3)) (v : Vec k N)
    (p : Vec k 3) (b : k) : ((Finset.univ.filter (spike L v l p b)).card ≤ 1) := by
  apply Finset.card_le_one.mpr
  intro r hr s hs
  obtain ⟨br,lp,er⟩ := (Finset.mem_filter.mp hr).2
  obtain ⟨bs,_,es⟩ := (Finset.mem_filter.mp hs).2
  have eq := add_left_cancel (er.trans es.symm)
  have nz : p ≠ 0 := fun z ↦ lp (z ▸ map_zero l)
  have same := smul_left_injective k nz eq
  have rat := mul_right_cancel₀ lp same
  have den := right_ne_zero_of_mul br
  have den' := right_ne_zero_of_mul bs
  have bn := left_ne_zero_of_mul (left_ne_zero_of_mul br)
  field_simp [den,den'] at rat
  apply mul_left_cancel₀ bn
  linear_combination rat

omit [Fintype k] in
theorem spike_support (L : Vec k N →ₗ[k] Vec k 3) (l : Dual k (Vec k 3)) (v : Vec k N)
    (p : Vec k 3) {b r} (h : spike L v l p b r) : ∃ μ : k, p = μ • L v := by
  obtain ⟨br,lp,eq⟩ := h
  let c := b*r/(b+r)*l p
  have nz : c ≠ 0 := mul_ne_zero (div_ne_zero (left_ne_zero_of_mul br) (right_ne_zero_of_mul br)) lp
  have ev : L v = -(c • p) := eq_neg_of_add_eq_zero_left eq
  refine ⟨-c⁻¹,?_⟩
  rw [ev,smul_neg,neg_smul,neg_neg,←mul_smul,inv_mul_cancel₀ nz,one_smul]

end DimensionGrowth.QuadricRegularFactor
