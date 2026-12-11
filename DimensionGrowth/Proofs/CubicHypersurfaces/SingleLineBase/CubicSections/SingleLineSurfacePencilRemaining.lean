/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilSpaceSharp
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceSquareHeightRemaining

/-! The rank-three quadric image always has an original two-dimensional
translation pencil whose products with the linear binary forms generate all
cubics. A bounded-height pencil therefore suffices at any original height. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Pointwise
namespace DimensionGrowth
namespace BinaryOutputCoordinates

private theorem diagonalSquareProducts (k : Type) [Field k] :
    homogeneousSubmodule (Fin 2) k 1 * Submodule.span k (Set.range (fun i : Fin 2 ↦ (X i : Poly k 2)^2))=
      homogeneousSubmodule (Fin 2) k 3 := by
  let S := Submodule.span k (Set.range (fun i : Fin 2 ↦ (X i : Poly k 2)^2))
  let H := homogeneousSubmodule (Fin 2) k
  have sub : S≤H 2 := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact (isHomogeneous_X k i).pow 2)
  have each (i j : Fin 2) : X i*X j^2∈H 1*S :=
    Submodule.mul_mem_mul (isHomogeneous_X k i) (Submodule.subset_span (Set.mem_range_self j))
  apply le_antisymm (Submodule.mul_le.mpr (fun x hx y hy ↦ (show x.IsHomogeneous 1 from hx).mul (show y.IsHomogeneous 2 from sub hy)))
  let R := Set.range (X : Fin 2 → Poly k 2)
  have eq : H 3=Submodule.span k ((R*R)*R) := by
    change homogeneousSubmodule (Fin 2) k 3=_
    rw [←homogeneousSubmodule_one_pow,pow_succ,pow_two,homogeneousSubmodule_one_eq_span_X,
      Submodule.span_mul_span,Submodule.span_mul_span]
  change H 3≤H 1*S
  rw [eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,_,⟨l,rfl⟩,rfl⟩
  change X i*X j*X l∈H 1*S
  by_cases ij : i=j
  · subst j
    rw [show (X i : Poly k 2)*X i*X l=X l*X i^2 by ring]
    exact each l i
  by_cases il : i=l
  · subst l
    rw [show (X i : Poly k 2)*X j*X i=X j*X i^2 by ring]
    exact each j i
  have jl : j=l := by fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all
  subst l
  rw [show (X i : Poly k 2)*X j*X j=X i*X j^2 by ring]
  exact each i j

/-- The two rows may be chosen to give X₀² and X₁², over the original
field. This asserts existence without imposing a height bound. -/
theorem squareDirections_contains_pencil {k : Type} [Field k] {n : ℕ} {F : Poly k n} {U : Submodule k (Vec k n)}
    (sq : squareDirections F U) : ∃ V≤U,pencilDirections F V := by
  obtain ⟨M⟩ := (squareSpace_iff_nonempty U).mp sq.2
  let Q (i : Fin 2) := (X i : Poly k 2)^2
  have ind : LinearIndependent k Q := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel j
    have eq := congrArg (eval (Pi.single j (1:k))) rel
    fin_cases j <;> simpa [smul_eq_C_mul,Q,Pi.single_apply,Fin.sum_univ_two] using eq
  choose u hu using fun i ↦ (show Q i∈M.D.range from (M.quadrics sq.1).symm ▸ (isHomogeneous_X k i).pow 2)
  let W := Submodule.span k (Set.range u)
  have same : M.D ∘ u=Q := funext hu
  have rank : finrank k W=2 := (finrank_span_eq_card ((same.symm ▸ ind : LinearIndependent k (M.D ∘ u)).of_comp M.D)).trans
    (Fintype.card_fin 2)
  let V := W.map U.subtype
  let e := Submodule.equivMapOfInjective U.subtype U.subtype_injective W
  let D := (M.D.comp W.subtype).comp e.symm.toLinearMap
  have contained : V≤U := by rintro _ ⟨a,_,rfl⟩;exact a.property
  have value (v : V) : ((e.symm v).val : Vec k n)=v.val := congrArg Subtype.val (e.apply_symm_apply v)
  have range : D.range=Submodule.span k (Set.range Q) := by
    rw [show D=(M.D.comp W.subtype).comp e.symm.toLinearMap from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective),
      LinearMap.range_comp,Submodule.range_subtype,show W=Submodule.span k (Set.range u) from rfl,
      Submodule.map_span,←Set.range_comp,same]
  refine ⟨V,contained,e.finrank_eq.symm.trans rank,M.L,D,M.onto,contained.trans M.ker,
    (M.inj.comp Subtype.val_injective).comp e.symm.injective,fun a ↦ M.quad _,?_,?_⟩
  · rw [range];exact diagonalSquareProducts k
  · intro x a
    change eval (x+a.val) F=eval x F+eval (M.L x) (M.D (e.symm a).val)
    rw [←value a]
    exact M.trans x (e.symm a).val

end BinaryOutputCoordinates
open BinaryOutputCoordinates

/-- Both remaining `Claim.singleLineSurfaceImage` families exclude every bounded-height original
translation pencil. In the quadric case at least one such pencil exists
in each square three-space. -/
theorem singleLineSurfaceImage_iff_largePencilHeight (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) (A : ℝ) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage ∧
        ∀ V,pencilDirections F V → A<planeHeight V) ∧
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
        (fun M ↦ M.singleLineSurfaceShapes ∧ M.hasBinarySquareOutputs) ∧
        (∃ U,squareDirections F U) ∧ (∀ U,squareDirections F U → A<planeHeight U) ∧
        ∀ V,pencilDirections F V → A<planeHeight V) := by
  rw [singleLineSurfaceImage_iff_largeSquareHeight finite five A]
  constructor
  · intro all K _ _ n
    obtain ⟨⟨c,cp,cubic⟩,d,dp,quad⟩ := all K n
    exact ⟨⟨c,cp,fun F geo B big h ↦ cubic F geo B big ⟨h.1,h.2.1⟩⟩,
      ⟨d,dp,fun F geo B big h ↦ quad F geo B big ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩⟩
  intro all K _ _ n
  obtain ⟨⟨c,cp,cubic⟩,d,dp,quad⟩ := all K n
  obtain ⟨a,ap,short⟩ := pencilDirections_height_count K n A
  have extract {F : Poly K n} {S : NormalForms (Alg K) 4 4 → Prop} (model : geomNormal F 4 4 S) : 5≤n := by
    obtain ⟨_,⟨L,sur,_⟩,_⟩ := model
    have dim := LinearMap.finrank_le_finrank_of_surjective sur
    rw [finrank_prod,finrank_fin_fun,finrank_fin_fun] at dim
    omega
  constructor
  · refine ⟨max a c,ap.trans_le (le_max_left ..),?_⟩
    rintro F geo B big ⟨cod,shape⟩
    by_cases small : ∃ V,pencilDirections F V ∧ planeHeight V≤A
    · exact (short F geo B big ⟨extract shape,small⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by linarith) _))
    · exact (cubic F geo B big ⟨cod,shape,fun V h ↦ lt_of_not_ge fun lt ↦ small ⟨V,h,lt⟩⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _))
  · refine ⟨max a d,ap.trans_le (le_max_left ..),?_⟩
    rintro F geo B big ⟨cod,shape,ex,tall⟩
    by_cases small : ∃ V,pencilDirections F V ∧ planeHeight V≤A
    · exact (short F geo B big ⟨extract shape,small⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (by linarith) _))
    · exact (quad F geo B big ⟨cod,shape,ex,tall,fun V h ↦ lt_of_not_ge fun lt ↦ small ⟨V,h,lt⟩⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _))

end DimensionGrowth
