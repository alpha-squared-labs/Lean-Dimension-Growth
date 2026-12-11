/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareMixedTranslations
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import Mathlib.LinearAlgebra.Dual.Lemmas
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareSpaceSharp
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateBox

/-! Original quotient classes and the actual plane of free translations at
a noncentral binary slope. The first lattice minimum and the Plücker
height of this plane pay for the height of the original three-space. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame
variable {k : Type} [Field k] {n : ℕ} {F : Poly k n} {U : Submodule k (Vec k n)} (M : SquareFrame F U)

/-- For fixed binary input t the free translations preserving a value of F. -/
def fibrePlane (t : Vec k 2) : Submodule k (Vec k n) :=
  ((aeval (R:=k) t).toLinearMap.comp M.D).ker.map U.subtype

theorem fibrePlane_mem_iff (t : Vec k 2) (v : Vec k n) :
    v∈M.fibrePlane t ↔ ∃ u : U,u.val=v ∧ eval t (M.D u)=0 := by
  constructor <;> rintro ⟨u,h₁,h₂⟩ <;> exact ⟨u,h₂,h₁⟩

theorem fibrePlane_smul (t : Vec k 2) (a : k) (na : a≠0) : M.fibrePlane (a • t)=M.fibrePlane t := by
  ext v
  simp only [fibrePlane_mem_iff,(M.quad _).eval_smul,mul_eq_zero,pow_ne_zero 2 na,false_or]

theorem fibrePlane_finrank (three : finrank k U=3) {t : Vec k 2} (nt : t≠0) :
    finrank k (M.fibrePlane t)=2 := by
  obtain ⟨j,unit⟩ : ∃ j,t j≠0 := by by_contra! z;exact nt (funext z)
  let f : Module.Dual k U := (aeval (R:=k) t).toLinearMap.comp M.D
  have nf : f≠0 := by
    intro z
    obtain ⟨u,eq⟩ := (show X j^2∈M.D.range from (M.quadrics three).symm ▸ (isHomogeneous_X k j).pow 2)
    have h : eval t (M.D u)=0 := LinearMap.congr_fun z u
    exact pow_ne_zero 2 unit (by simpa [eq] using h)
  have rk := f.finrank_ker_add_one_of_ne_zero nf
  rw [three] at rk
  have dim := (Submodule.equivMapOfInjective U.subtype U.subtype_injective f.ker).finrank_eq
  change finrank k ↥(f.ker.map U.subtype)=2
  omega

/-- An entire nonempty fibre of the original quotient on the zero set,
before imposing an integral box. -/
theorem zeroFibre_eq_translate (x : Vec k n) (van : eval x F=0) :
    {y : Vec k n | U.mkQ y=U.mkQ x ∧ eval y F=0}=translateSet (M.fibrePlane (M.L x)) x := by
  ext y
  change (U.mkQ y=U.mkQ x ∧ eval y F=0) ↔ y-x∈M.fibrePlane (M.L x)
  rw [M.fibrePlane_mem_iff]
  have key : U.mkQ y=U.mkQ x ↔ y-x∈U := by
    rw [←sub_eq_zero,←map_sub];exact Submodule.Quotient.mk_eq_zero U
  rw [key]
  constructor
  · rintro ⟨mem,zero⟩
    let u : U := ⟨y-x,mem⟩
    refine ⟨u,rfl,?_⟩
    have eq := M.trans x u
    rw [show x+u.val=y by dsimp [u];abel,zero,van,zero_add] at eq
    exact eq.symm
  · rintro ⟨u,eq,h⟩
    refine ⟨eq ▸ u.property,?_⟩
    have read := M.trans x u
    rwa [eq,add_sub_cancel,van,h,add_zero] at read

private theorem plane_minimum_box (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c≥(1:ℝ),∀ (V : Submodule K (Vec K n)),finrank K V=2 → ∀ (x : Vec K n) (H B A : ℝ),
      0<H → 1≤B → 1≤A → H≤A*B → H≤A*relMinimum V 1 → H*B≤A*planeHeight V →
      CardBound (translateSet V x ∩ integralBox K n B) (c*A*B/H) := by
  obtain ⟨d,one,minima⟩ := latticeMinima K n
  refine ⟨d^2,one_le_pow₀ one,?_⟩
  intro V dim x H B A hp bo ao small first height
  obtain ⟨price,_,pack⟩ := minima V
  have cap := pack x B bo
  rw [dim] at cap price
  simp only [Fin.prod_univ_two,Fin.val_zero,Fin.val_one,Nat.zero_add,Nat.reduceAdd] at cap price
  have p₁ : 0<relMinimum V 1 := zero_lt_one.trans_le (relMinimum_one_le V (by decide) (by omega))
  have p₂ : 0<relMinimum V 2 := zero_lt_one.trans_le (relMinimum_one_le V (by decide) (by omega))
  have mono : relMinimum V 1≤relMinimum V 2 := relMinimum_mono V (by decide) (by omega)
  have dp := zero_lt_one.trans_le one
  have bp := zero_lt_one.trans_le bo
  have ap := zero_lt_one.trans_le ao
  apply cap.weaken
  by_cases full : relMinimum V 2≤B
  · rw [max_eq_right ((one_le_div p₂).mpr full),max_eq_right ((one_le_div p₁).mpr (mono.trans full))]
    have h := height.trans (mul_le_mul_of_nonneg_left price ap.le)
    apply (le_div_iff₀ hp).mpr
    field_simp
    nlinarith only [h]
  · rw [max_eq_left ((div_le_one p₂).mpr (le_of_not_ge full)),mul_one]
    have m : max 1 (B/relMinimum V 1)≤A*B/H := max_le ((one_le_div hp).mpr small)
      ((div_le_div_iff₀ p₁ hp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left first bp.le]))
    have dd : d≤d^2 := by nlinarith only [mul_le_mul_of_nonneg_left one dp.le]
    exact (mul_le_mul dd m (le_max_left .. |>.trans' zero_le_one) (sq_nonneg d)).trans_eq (by ring)

variable {K : Type} [Field K] [NumberField K]

/-- The original box bound includes arbitrarily growing Plücker heights H
up to A B. At each retained point the free plane has height at least H B/A
and first relative minimum at least H/A. -/
theorem largeFibrePlanes_box (K : Type) [Field K] [NumberField K] (m : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ),∀ {F : Poly K (m+3)} {U : Submodule K (Vec K (m+3))} (M : SquareFrame F U),
      finrank K U=3 → ∀ B≥(1:ℝ),planeHeight U≤A*B →
      CardBound {x∈zeroBox F B | M.L x≠0 ∧
        planeHeight U≤A*relMinimum (M.fibrePlane (M.L x)) 1 ∧
        planeHeight U*B≤A*planeHeight (M.fibrePlane (M.L x))} (C*B^(m+1)) := by
  classical
  obtain ⟨a,pa,classes⟩ := smallRadical_quotientClasses K (m+3) m
  obtain ⟨c,one,planes⟩ := plane_minimum_box K (m+3)
  refine ⟨a*c*A,by positivity [zero_lt_one.trans_le one,zero_lt_one.trans_le ao],?_⟩
  intro F U M three B bo price
  let S := {x∈zeroBox F B | M.L x≠0 ∧ planeHeight U≤A*relMinimum (M.fibrePlane (M.L x)) 1 ∧
    planeHeight U*B≤A*planeHeight (M.fibrePlane (M.L x))}
  let I := U.mkQ '' S
  have num := (classes U B (by omega) bo).subset (Set.image_mono (show S⊆integralBox K (m+3) B from fun _ h ↦ h.1.1))
  let W (i : I) := {x∈S | U.mkQ x=i.val}
  have each (i : I) : CardBound (W i) (c*A*B/planeHeight U) := by
    obtain ⟨y,hy,eq⟩ := i.property
    have bound := planes (M.fibrePlane (M.L y)) (M.fibrePlane_finrank three hy.2.1) y (planeHeight U) B A
      (Height.mulHeight_pos _) bo ao price hy.2.2.1 hy.2.2.2
    apply bound.subset
    intro x hx
    refine ⟨?_,hx.1.1.1⟩
    rw [←M.zeroFibre_eq_translate y hy.1.2]
    exact ⟨hx.2.trans eq.symm,hx.1.1.2⟩
  have bound := cardBound_of_set_cover num S W (fun x hx ↦ ⟨⟨U.mkQ x,⟨x,hx,rfl⟩⟩,hx,rfl⟩)
    (div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans one) (zero_le_one.trans ao)) (zero_le_one.trans bo)) (Height.mulHeight_pos _).le) each
  apply bound.weaken
  apply le_of_eq
  change a * planeHeight U * B ^ m * (c*A*B/planeHeight U) = (a*c*A)*B^(m+1)
  rw [pow_succ]
  have hp : planeHeight U≠0 := (Height.mulHeight_pos _).ne'
  field_simp [hp]

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
