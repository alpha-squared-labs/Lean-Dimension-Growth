/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In the common intersection of the two quadric spans, the sum of
the radicals is singular. In every class modulo this sum the quadratic
polar vanishes at the base point for every vector spanned by the actual
point differences. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- The whole sum of a pair of mutually contained flag radicals is
singular in the original cubic. Descent of the spans is unnecessary. -/
theorem sharedFlagRadicals_singularSum {k : Type} [Field k] [CharZero k] {n R R' : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A A' S S' H : Submodule k (Vec k n)} (one : normalFlag F A S H R)
    (two : normalFlag F A' S' H R') (shared : A' ≤ S) :
    ((A ⊔ A' : Submodule k (Vec k n)) : Set _) ⊆ singularCone F := by
  intro p hp
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hp
  apply (cubicHessian_self_zero_iff hom _).mp
  have add : hessian F (u+v)=hessian F u+hessian F v := by simp only [← cubicHessianMap_apply hom,map_add]
  rw [add,Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_add,normalFlag_radicalHessian hom one hu u (one.1 hu),
    normalFlag_radicalHessian hom one hu v (shared hv),normalFlag_radicalHessian hom two hv v (two.1 hv),
    cubicHessian_mul_swap hom v u,normalFlag_radicalHessian hom one hu v (shared hv),add_zero,add_zero]

/-- Singular differences descend on the original sum of subspaces. -/
theorem conjugateRadicals_groundSumSingular {K : Type} [Field K] [CharZero K] {n R R' : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {A A' S S' H : Submodule (Alg K) (Vec (Alg K) n)}
    (one : normalFlag (geometric F) A S H R) (two : normalFlag (geometric F) A' S' H R') (shared : A' ≤ S)
    {D : Submodule K (Vec K n)} (sum : baseSpace D=A ⊔ A') : (D : Set _) ⊆ singularCone F := by
  let ι := algebraMap K (Alg K)
  intro v hv
  have ext : extendVec ι v ∈ baseSpace D := Submodule.subset_span ⟨v,hv,rfl⟩
  have geom := sharedFlagRadicals_singularSum (hom.map ι) one two shared (sum ▸ ext)
  refine ⟨ι.injective ?_,fun i ↦ ι.injective ?_⟩
  · rw [map_zero,MvPolynomial.map_eval]; exact geom.1
  · rw [map_zero,MvPolynomial.map_eval,← pderiv_map]; exact geom.2 i

/-- Classes whose actual point differences span a direction with
geometrically integral quadratic polar. A nonintegral vector in the
span is allowed and is replaced by bounded integral directions. -/
@[expose] def regularPolarClassPoints {k : Type} [Field k] {n : ℕ} (F : Poly k n) (D : Submodule k (Vec k n))
    (X : Set (Vec k n)) : Set (Vec k n) :=
  {p ∈ X | ∃ h ∈ originalDifferenceSpan {x ∈ X | D.mkQ x=D.mkQ p} p, 3 ≤ (hessian F h).rank}

private theorem hessianMinor_directionTest {k : Type} [Field k] {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {p : Vec k n} (rank : 3 ≤ (hessian F p).rank) :
    ∃ P : Poly k n, P.totalDegree ≤ 3 ∧ eval p P ≠ 0 ∧ ∀ v, eval v P ≠ 0 → 3 ≤ (hessian F v).rank := by
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp rank
  let M := Matrix.of fun i j ↦ pderiv (a i) (pderiv (b j) F)
  have ev (v) : eval v M.det = ((hessian F v).submatrix a b).det := (eval v).map_det _
  have deg : M.det.totalDegree ≤ 3 := (totalDegree_det_le (M:=M) (d:=1)
    (fun i j ↦ (show (pderiv (a i) (pderiv (b j) F)).IsHomogeneous 1 from
      (show (pderiv (b j) F).IsHomogeneous 2 from hom.pderiv).pderiv).totalDegree_le)).trans (by decide)
  exact ⟨M.det,deg,fun h ↦ minor ((ev p).symm.trans h),fun v h ↦ (flagFrame_rank_iff_minor _ _).mpr ⟨a,b,(ev v) ▸ h⟩⟩

/-- In a regular class each point has a four-tag encoding by a bounded
integral direction whose quadratic polar is geometrically integral and
vanishes at that same point. -/
theorem regularPolarClass_encodings (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (X : Set (Vec K n)) (B : ℝ),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 1 ≤ B → X ⊆ zeroBox F B →
      ∀ q : Vec K n ⧸ D, ∃ (tag : Vec K n → Fin 4) (f : Vec K n → Vec K n),
        Set.InjOn (fun x ↦ (tag x,f x)) {x ∈ regularPolarClassPoints F D X | D.mkQ x=q} ∧
        ∀ x ∈ regularPolarClassPoints F D X, D.mkQ x=q → f x ∈ D ∧ f x ∈ integralBox K n (c*B) ∧
          geoForm 2 (polar F (f x)) ∧ eval x (polar F (f x))=0 := by
  classical
  obtain ⟨c,hc,openDir⟩ := shortFibre_openDirections K n 3
  refine ⟨c,hc,?_⟩
  intro F D X B hom singular one box q
  let T := regularPolarClassPoints F D X
  by_cases somePoint : ∃ p ∈ T, D.mkQ p=q
  · obtain ⟨p,hp,rfl⟩ := somePoint
    let Y := {x ∈ X | D.mkQ x=D.mkQ p}
    let V := originalDifferenceSpan Y p
    obtain ⟨v,hv,rank⟩ := hp.2
    obtain ⟨P,deg,hit,witness⟩ := hessianMinor_directionTest hom rank
    have toD : V ≤ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero D).mp (show D.mkQ (x-p)=0 by rw [map_sub,hx.2,sub_self])
    let l := dotProductEquiv K (Fin n) (gradientAt F p)
    have vzero : V ≤ l.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      have diff := toD (Submodule.subset_span (Set.mem_image_of_mem (fun z ↦ z-p) hx))
      have vanish := smallRadical_actualPolar hom (box hx.1).2 (box hp.1).2 (singular diff)
      rw [eval_polar_eq_dot_gradient] at vanish
      exact (dotProduct_comm _ _).trans vanish
    obtain ⟨tag,f,inj,fit⟩ := openDir Y p B ⟨hp.1,rfl⟩ one (fun _ hx ↦ (box hx.1).1) P deg ⟨v,hv,hit⟩
    refine ⟨tag,f,inj.injOn,?_⟩
    intro x hx same
    obtain ⟨inV,short,val⟩ := fit x ⟨hx.1,same⟩
    have h := (cubicPolar_homogeneous hom (f x))
    have high : 3 ≤ effective (polar F (f x)) := by
      rw [← quadricHessian_rank_effective h,show quadricHessian K n (polar F (f x))=hessian F (f x) from cubicHessianMap_apply hom _]
      exact witness _ val
    have diff := toD (Submodule.subset_span (Set.mem_image_of_mem (fun z ↦ z-p) (show x ∈ Y from ⟨hx.1,same⟩)))
    refine ⟨toD inV,short,quadratic_geoForm_of_threeEffective h high,?_⟩
    have shift := singularSpace_radicalPolarShift hom D singular (toD inV) diff p
    rw [show p+(x-p)=x by abel] at shift
    rw [shift,eval_polar_eq_dot_gradient]
    exact (dotProduct_comm _ _).trans (vzero inV)
  · refine ⟨0,0,?_,?_⟩
    · intro x hx; exact False.elim (somePoint ⟨x,hx.1,hx.2⟩)
    · intro x hx same; exact False.elim (somePoint ⟨x,hx,same⟩)

end DimensionGrowth
