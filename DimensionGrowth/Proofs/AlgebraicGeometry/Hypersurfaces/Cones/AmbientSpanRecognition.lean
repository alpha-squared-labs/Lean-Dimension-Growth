/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDeterminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! Reduction of the classification for a spanning singular component to constructing a ternary linear
determinant on the vertex-free cubic. The original-coordinate count
uses the uniform estimates in `Claim.determinantAndSections` and `Claim.basesThroughFive`. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Any translation preserving a spanning cone of singular points is
a vertex of the cubic. Only the given single translation is needed. -/
theorem spanningSingular_translationVertex {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {S : Set (Vec k n)} (span : Submodule.span k S=⊤)
    (sing : S⊆singularCone F) (origin : 0∈S) {v : Vec k n} (translate : ∀ x∈S, x+v∈S) :
    v∈vertex F := by
  have grad (x) (hx : x∈S) : gradientAt F x=0 := funext (sing hx).2
  have atV : v∈S := by simpa using translate 0 origin
  have incl : Submodule.span k S≤(hessian F v).mulVecLin.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    have add := cubicGradient_add hom x v
    rw [grad _ (translate x hx),grad _ hx,grad _ atV,zero_add,add_zero,cubicHessian_mul_swap hom] at add
    exact add.symm
  have zero : (hessian F v).mulVecLin=0 := LinearMap.ext (fun x ↦ incl (span ▸ Submodule.mem_top))
  have hess : cubicHessianMap F v=0 := by
    rw [cubicHessianMap_apply hom]
    apply Matrix.mulVecLin_injective
    simpa using zero
  change v∈(Fintype.linearCombination k (fun i ↦ pderiv i F)).ker
  rw [←cubicHessianMap_ker hom]
  exact hess

/-- The remaining construction concerns a geometrically irreducible
cubic in its effective coordinates and a fixed non-conical spanning
component of its singular locus. Here the affine codimension is four. -/
@[expose] def spanningCubicDeterminantConstruction : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (s : ℕ) (F : Poly k s) (S : Set (Vec k s)),
    F.IsHomogeneous 3 → Irreducible F → effective F=s → 8≤s →
    maxSingularComponent F S → Submodule.span k S=⊤ → affineDim S=↑(s-4) →
    (∀ v : Vec k s, (∀ x∈S, x+v∈S) → v=0) →
    ∃ L : Vec k s →ₗ[k] Mat k 3, ∀ x, eval x F=(L x).det

/-- An effective-base matrix from the geometric construction lifts
over the geometric field to a determinant model for the original
coordinates, for any number of vertex variables. -/
theorem ambientSpan_geometry_of_baseDeterminant {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (geo : geoForm 3 F) (cod : singularCodim F 3) (span : spanCase F 0)
    (construct : ∀ (G : Poly (Alg K) (effective F)) (S : Set (Vec (Alg K) (effective F))),
      G.IsHomogeneous 3 → Irreducible G → effective G=effective F → 8≤effective F →
      maxSingularComponent G S → Submodule.span (Alg K) S=⊤ → affineDim S=↑(effective F-4) →
      (∀ v : Vec (Alg K) (effective F), (∀ x∈S,x+v∈S) → v=0) →
      ∃ M : Vec (Alg K) (effective F) →ₗ[Alg K] Mat (Alg K) 3,∀ x,eval x G=(M x).det) :
    effective F≤9 ∧ (8≤effective F → detHigh (geometric F)) := by
  classical
  by_cases high : 8≤effective F
  · let s := effective F
    let k := Alg K
    obtain ⟨G,L,onto,values⟩ := effective_presentation (s:=s) F rfl
    have geoG := surjectiveQuotient_geoForm L onto geo values
    obtain ⟨d,dim,codG⟩ := ((surjectiveQuotient_singularGeometry L onto geo values).1 3).mp cod
    obtain ⟨S,component,width⟩ := (surjectiveQuotient_spanCase L onto values 0).mp span
    have fullSpan : Submodule.span k S=⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa only [k,add_zero,finrank_fin_fun] using width)
    have full : effective (geometric G)=s :=
      (effective_baseChange (E:=k) G).trans (surjectiveQuotient_effective L onto values).symm
    have atOrigin : (0 : Vec k s)∈S := by
      obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
        (fun (empty : S=∅) ↦ component.2.1.ne_top (empty ▸ vanishingIdeal_empty))
      simpa using component.1.2 0 x hx
    have dimension : affineDim S=↑(s-4) :=
      (component.2.2.2.trans dim).trans (congrArg _ (show d=s-4 by omega))
    have noTranslations (v : Vec k s) (stable : ∀ x∈S, x+v∈S) : v=0 := by
      let D := Fintype.linearCombination k (fun i ↦ pderiv i (geometric G))
      have rk : effective (geometric G)+finrank k D.ker=s := (vertex_kernel_rank _).2
      have kv : D.ker=⊥ := Submodule.finrank_eq_zero.mp (by rw [full] at rk; omega)
      have inside : v∈D.ker := spanningSingular_translationVertex (geoG.1.map _) fullSpan component.2.2.1 atOrigin stable
      rw [kv] at inside
      exact inside
    obtain ⟨M,det⟩ := construct (geometric G) S (geoG.1.map _) geoG.2 full high component fullSpan dimension noTranslations
    let P := (L.toMatrix'.map (algebraMap K k)).mulVecLin
    have ground : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
    have eq : geometric F=linearPullback P (geometric G) := ground ▸ linearPullback_baseChange _ L G
    obtain ⟨Z,original,width⟩ := span
    have all : Submodule.span k Z=⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa only [k,add_zero,finrank_fin_fun] using width)
    have result := spanningSingular_linearDeterminant (geo.1.map _) original.2.1 all original.2.2.1 (M.comp P)
      (fun x ↦ ((eq ▸ eval_linearPullback P x (geometric G)) : eval x (geometric F)=_).trans (det (P x)))
    simpa only [geometric,effective_baseChange] using result
  · exact ⟨by omega,fun h ↦ (high h).elim⟩

/-- Specialize the dimension-uniform determinant construction to the vertex-free cubic over the
algebraic closure. -/
theorem ambientSpan_geometry_of_determinantConstruction
    (construct : spanningCubicDeterminantConstruction) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (geo : geoForm 3 F) (cod : singularCodim F 3) (span : spanCase F 0) :
    effective F≤9 ∧ (8≤effective F → detHigh (geometric F)) :=
  ambientSpan_geometry_of_baseDeterminant geo cod span (construct (Alg K) (effective F))

/-- The arithmetic conclusion in the original height follows uniformly
from the geometric construction, the high determinant bound and the
bound for all cones with at most seven effective variables. -/
theorem ambientSpanRecognition_of_determinantConstruction (construct : spanningCubicDeterminantConstruction)
    (determinants : Claim.determinantAndSections) (small : Claim.basesThroughFive) :
    Claim.ambientSpanRecognition := by
  intro K _ _ n
  refine ⟨fun _ geo cod span ↦ ambientSpan_geometry_of_determinantConstruction construct geo cod span,?_⟩
  apply ((small K n).union (determinants K n).withEpsilon).monoFamily
  rintro F B geo ⟨cod,span⟩
  by_cases high : 8≤effective F
  · exact Or.inr ((ambientSpan_geometry_of_determinantConstruction construct geo cod span).2 high)
  · exact Or.inl (by omega)

end DimensionGrowth
