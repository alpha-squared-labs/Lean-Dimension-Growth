/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPairCentreCount
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! When the tangent gradient is outside the common frequency space, at
most one nonzero value of the translated scalar survives. Its fibre in the
two original endpoint scalars injects into the first endpoint coordinate. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

omit [Fintype k] in
theorem pairScale_eq (a : Vec k 2) (den : a 0+a 1≠0) : pairScale a=a 0*a 1/(a 0+a 1) := by
  unfold pairScale
  field_simp
  ring

omit [Fintype k] in
private theorem first_injective (a b : Vec k 2) (ha : a 0*a 1*(a 0+a 1)≠0)
    (hb : b 0*b 1*(b 0+b 1)≠0) (scalar : pairScale a=pairScale b) (first : a 0=b 0) : a=b := by
  have nz := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
  rw [pairScale_eq a (mul_ne_zero_iff.mp ha).2,pairScale_eq b (mul_ne_zero_iff.mp hb).2,
    div_eq_div_iff (mul_ne_zero_iff.mp ha).2 (mul_ne_zero_iff.mp hb).2,←first] at scalar
  have eq : a 0^2*(a 1-b 1)=0 := by linear_combination scalar
  have last := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ nz))
  funext i;fin_cases i;exact first;exact last

@[expose] def singleCurveTerm (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2))) (a : Vec k 2) : ℂ :=
  if front (n:=2) (gradientAt F (front (n:=N+2) z))∉curveFrequencySpace P M.test ∧
      pairFrequency F (front z) (back z) a∈curveFrequencySpace P M.test then
    genericPairTerm ψ F mask M.test (front z) (back z) a else 0

theorem singleCurveTerm_live (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2))) (a : Vec k 2)
    (nz : singleCurveTerm P F ψ mask M z a≠0) :
    a 0*a 1*(a 0+a 1)≠0 ∧ front (n:=2) (gradientAt F (front (n:=N+2) z))∉curveFrequencySpace P M.test ∧
      pairFrequency F (front z) (back z) a∈curveFrequencySpace P M.test := by
  unfold singleCurveTerm at nz
  split_ifs at nz with on
  · refine ⟨?_,on⟩
    intro dead;exact nz (by simp only [genericPairTerm,dead,ne_eq,not_true_eq_false,ite_false])
  · exact (nz rfl).elim

/-- The normalization pays one power of the field size for every
pointwise bound on the original fixed-scalar summands. -/
theorem singleCurve_average (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2)))
    (A : ℝ) (nn : 0≤A) (bound : ∀ a,singleCurveTerm P F ψ mask M z a≠0 →
      ‖genericPairTerm ψ F mask M.test (front z) (back z) a‖≤residueSize k*A) :
    ‖scalarPlaneAverage (singleCurveTerm P F ψ mask M z)‖≤A := by
  let T := singleCurveTerm P F ψ mask M z
  let S := univ.filter fun a ↦ T a≠0
  have nz (a : Vec k 2) (ha : a∈S) : T a≠0 := (mem_filter.mp ha).2
  have valid (a : Vec k 2) (ha : a∈S) := singleCurveTerm_live P F ψ mask M z a (nz a ha)
  have size : S.card≤Fintype.card k := by
    apply card_le_card_of_injOn (f:=fun a ↦ a 0) (t:=univ) (fun _ _ ↦ mem_univ _)
    intro a ha b hb eq
    have x := valid a ha
    have y := valid b hb
    exact first_injective a b x.1 y.1 (scalar_unique _ _ _ x.2.1 x.2.2 y.2.2) eq
  apply average_norm_le
  rw [←sum_subset (subset_univ S) (fun a _ ha ↦ by
    have zero : T a=0 := not_ne_iff.mp fun h ↦ ha (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (congrArg norm zero).trans norm_zero)]
  have sum := sum_le_sum (s:=S) (f:=fun a ↦ ‖T a‖) (g:=fun _ ↦ residueSize k*A) (fun a ha ↦ by
    have x := valid a ha
    simpa only [T,singleCurveTerm,ite_eq_left x.2] using bound a (nz a ha))
  apply sum.trans
  simp only [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (Fintype.card k:ℝ)*(residueSize k*A) := mul_le_mul_of_nonneg_right (by exact_mod_cast size)
      (mul_nonneg (Nat.cast_nonneg _) nn)
    _ = _ := by change residueSize k*(residueSize k*A)=_;ring

theorem singleCurve_activeBound [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (rank : ∀ t,M.test t → (P.matrix t).rank=r)
    (active : ∀ t,M.test t → eta P t≠0) (z : Vec k ((N+2)+(N+2))) :
    ‖scalarPlaneAverage (singleCurveTerm P F ψ mask M z)‖≤4*residueSize k^((N:ℝ)-r/2) := by
  let B := residueSize k^((N:ℝ)-r/2)
  have nn : 0≤B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply singleCurve_average _ _ _ _ _ _ _ (mul_nonneg (by norm_num) nn)
  intro a live
  have hit := singleCurveTerm_live P F ψ mask M z a live
  have size := actualCentres_active P M _ (mul_ne_zero_iff.mp hit.1).2 (pairFrequency F (front z) (back z) a) active
  have lim : ((actualCentres P M (a 0+a 1) (pairFrequency F (front z) (back z) a)).card:ℝ) ≤ (residueSize k+1)*2 := by unfold residueSize;exact_mod_cast size
  have pos : 1≤residueSize k := by unfold residueSize;exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  exact (genericPairTerm_card ψ nt odd hom P model mask M rank _ _ a).trans
    ((mul_le_mul_of_nonneg_right (lim.trans (by linarith : (residueSize k+1)*2≤residueSize k*4)) nn).trans_eq (by ring))

end DimensionGrowth.MovingRadical
