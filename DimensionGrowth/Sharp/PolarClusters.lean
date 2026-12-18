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

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalDirections
public import DimensionGrowth.Sharp.Neighbours
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ConjugateRadicalDirections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel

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


open SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def group (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R : ℝ) (p : Vec K n) :=
  {x ∈ S | x-p ∈ D ∧ x-p ∈ integralBox K n R}

def space (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R : ℝ) (p : Vec K n) :=
  quotientFibreSpan D (group D S R p) p

def regularAt (F : Poly K n) (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R : ℝ) (p : Vec K n) :=
  ∃ v ∈ space D S R p, 3 ≤ (hessian F v).rank

theorem centreMem {R : ℝ} (hr : 1 ≤ R) (D : Submodule K (Vec K n)) {S : Set (Vec K n)}
    {p : Vec K n} (hp : p ∈ S) : p ∈ group D S R p := by
  refine ⟨hp,by simp,?_⟩
  rw [sub_self]
  refine ⟨fun i ↦ isIntegral_zero,fun i v ↦ ?_⟩
  have z : v ((0 : Vec K n) i) = 0 := v.val.map_zero
  rw [z]
  exact (pow_le_one₀ (le_refl _) zero_le_one).trans hr

theorem spaceSub (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R : ℝ) (p : Vec K n) :
    space D S R p ≤ D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact hx.1.2.1

theorem tagDirection (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (S : Set (Vec K n)) (R B : ℝ),
      F.IsHomogeneous 3 → (D : Set _) ⊆ singularCone F → 1 ≤ R → S ⊆ zeroBox F B →
      ∀ p ∈ S, regularAt F D S R p → ∃ (tag : Vec K n → Fin 4) (f : Vec K n → Vec K n),
        Function.Injective (fun x ↦ (tag x,f x)) ∧ ∀ x ∈ group D S R p,
          f x ∈ D ∧ f x ∈ integralBox K n (c*R) ∧ geoForm 2 (polar F (f x)) ∧ eval p (polar F (f x))=0 := by
  classical
  obtain ⟨c,hc,openDir⟩ := shortFibre_openDirections K n 3
  refine ⟨c,hc,?_⟩
  rintro F D S R B hom singular hr box p hp ⟨v,hv,rank⟩
  let Y := group D S R p
  let X := (fun x ↦ x-p) '' Y
  have here : 0 ∈ X := ⟨p,centreMem hr D hp,sub_self _⟩
  have width : X ⊆ integralBox K n R := by rintro _ ⟨x,hx,rfl⟩; exact hx.2.2
  have same : originalDifferenceSpan X 0 = space D S R p := by
    have eq : {x ∈ Y | D.mkQ x = D.mkQ p} = Y := by
      ext x
      exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,(Submodule.Quotient.eq D).mpr h.2.1⟩⟩
    change originalDifferenceSpan X 0 = originalDifferenceSpan {x ∈ Y | D.mkQ x = D.mkQ p} p
    rw [eq]
    simp [originalDifferenceSpan,X]
  obtain ⟨P,deg,hit,witness⟩ := hessianMinor_directionTest hom rank
  obtain ⟨tag,f,inj,fit⟩ := openDir X 0 R here hr width P deg ⟨v,same.symm ▸ hv,hit⟩
  let l := dotProductEquiv K (Fin n) (gradientAt F p)
  have vzero : space D S R p ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have vanish := smallRadical_actualPolar hom (box hx.1.1).2 (box hp).2 (singular hx.1.2.1)
    rw [eval_polar_eq_dot_gradient] at vanish
    exact (dotProduct_comm _ _).trans vanish
  refine ⟨fun x ↦ tag (x-p),fun x ↦ f (x-p),fun x y h ↦ sub_left_inj.mp (inj h),?_⟩
  intro x hx
  obtain ⟨mem,short,val⟩ := fit (x-p) ⟨x,hx,rfl⟩
  rw [same] at mem
  have h := cubicPolar_homogeneous hom (f (x-p))
  have high : 3 ≤ effective (polar F (f (x-p))) := by
    rw [← quadricHessian_rank_effective h,show quadricHessian K n (polar F (f (x-p)))=hessian F (f (x-p)) from cubicHessianMap_apply hom _]
    exact witness _ val
  refine ⟨spaceSub D S R p mem,short,quadratic_geoForm_of_threeEffective h high,?_⟩
  rw [eval_polar_eq_dot_gradient]
  exact (dotProduct_comm _ _).trans (vzero mem)

end DimensionGrowth.SharpKernel
