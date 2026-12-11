/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! The common radical line and the low-rank classes in the quadric-span count in effective rank eight.
A single quadratic cut removes every actual nonvertex displacement in the
intersection. On the complement, representatives and differences may be
counted in two different descended spaces. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- One active derivative on I gives a single nonzero homogeneous quadric
whose zero set contains the polar cut of each nonvertex direction of I. -/
theorem directionalRank_one_quadric {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (I : Submodule k (Vec k n)) (rank : directionalRank F I = 1) :
    ∃ q : Poly k n, q.IsHomogeneous 2 ∧ q ≠ 0 ∧
      ∀ h ∈ I, h ∉ vertex F → ∃ a : k, a ≠ 0 ∧ polar F h = a • q := by
  let W := Submodule.span k ((fun v ↦ polar F v) '' (I : Set _))
  obtain ⟨v,hv,nz⟩ : ∃ v ∈ I, polar F v ≠ 0 := by
    by_contra! van
    have bot : W = ⊥ := bot_unique (Submodule.span_le.mpr (by
      rintro _ ⟨x,hx,rfl⟩
      exact (Submodule.mem_bot k).mpr (van x hx)))
    change finrank k W = 1 at rank
    rw [bot,finrank_bot] at rank
    omega
  let q := polar F v
  let z : W := ⟨q,Submodule.subset_span ⟨v,hv,rfl⟩⟩
  have ne : z ≠ 0 := fun eq ↦ nz (congrArg Subtype.val eq)
  refine ⟨q,cubicPolar_homogeneous hom v,nz,?_⟩
  intro h hi active
  let w : W := ⟨polar F h,Submodule.subset_span ⟨h,hi,rfl⟩⟩
  obtain ⟨a,scalar⟩ := exists_smul_eq_of_finrank_eq_one rank ne w
  have val : a • q = polar F h := congrArg Subtype.val scalar
  refine ⟨a,?_,val.symm⟩
  rintro rfl
  exact active (val.symm.trans (zero_smul ..))

/-- Rank-three conjugate flags have a descended sum D of codimension five
and an intersection I with one active derivative. Off the common tangent
hyperplane and its single quadratic cut, only classes whose differences
have Hessian rank at most two require the boundary estimate. -/
theorem conjugateRankThree_classEstimate (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hn : 10 ≤ n) (A₀ N η : ℝ) (one : 1 ≤ A₀) (pN : 0 < N) (pos : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (H I D E : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → 2 ≤ B → shortFree F B → finrank K H+1=n → finrank K D+5=n →
      (D : Set _) ⊆ singularCone F → planeHeight D ≤ A₀*B^2 → directionalRank F I=1 → E ≤ D →
      (∀ h ∈ D, h ∉ I → (hessian F h).rank ≤ 2 → h ∈ E) →
      let R := (2:ℝ)^finrank ℚ K
      let U := integralBoxSpan E (R*B)
      (∀ h ∈ E, h ∈ integralBox K n (R*B) → h ∉ I →
        CardBound (U.mkQ '' {x ∈ zeroBox F B | x ∉ H ∧ eval x (polar F h) = 0})
          (N*planeHeight U*B^((n:ℝ)-finrank K U-2+η))) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨a,ha,hyper⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨b,hb,quad⟩ := cubicQuadric_zeroBox K n
  obtain ⟨c,hc,regular⟩ := regularPolarClass_count K n η pos
  obtain ⟨d,hd,low⟩ := shortPolarClassDifferences latticeMinima K n 5 (by omega) A₀ N η one pN pos
  refine ⟨a+b+c+d,by positivity,?_⟩
  intro F H I D E B cubic big free dimH dimD sing height rank sub classify R U image
  obtain ⟨q,homq,nq,all⟩ := directionalRank_one_quadric cubic.1 I rank
  let X := {x ∈ zeroBox F B | x ∉ H ∧ eval x q ≠ 0}
  let T := regularPolarClassPoints F D X
  let S := X \ T
  have unit : 1 ≤ B := by linarith
  have box : X ⊆ zeroBox F B := fun _ hx ↦ hx.1
  have reg : CardBound T (c*B^((n:ℝ)-2+η)) := regular F D B X cubic.1 sing big box
  have other : CardBound S (d*B^((n:ℝ)-2+η)) := by
    apply low F D E B S (fun h ↦ h ∉ I) cubic.1 unit free dimD height sing sub (fun _ hx ↦ box hx.1)
    · intro x hx y hy mem nonvertex
      have off : x-y ∉ I := by
        intro same
        obtain ⟨u,nu,factor⟩ := all _ same nonvertex
        have zero := smallRadical_actualPolar cubic.1 (box hx.1).2 (box hy.1).2 (sing mem)
        rw [factor,smul_eq_C_mul,map_mul,eval_C] at zero
        exact hy.1.2.2 ((mul_eq_zero.mp zero).resolve_left nu)
      have classEq : D.mkQ x=D.mkQ y := sub_eq_zero.mp ((map_sub D.mkQ x y).symm.trans
        ((Submodule.Quotient.mk_eq_zero D).mpr mem))
      have small : (hessian F (x-y)).rank ≤ 2 := by
        by_contra! large
        apply hy.2
        refine ⟨hy.1,x-y,Submodule.subset_span ?_,by omega⟩
        exact ⟨x,⟨hx.1,classEq⟩,rfl⟩
      exact ⟨classify _ mem off small,off⟩
    · intro h he short off
      apply (image h he short off).subset
      exact Set.image_mono (fun x hx ↦ ⟨box hx.1.1,hx.1.1.2.1,hx.2⟩)
  have combined := (((hyper F H B cubic dimH unit).union (quad F q B cubic homq nq unit)).union reg).union other
  apply (combined.subset (S:=zeroBox F B) (by
    intro x hx
    by_cases inside : x∈H
    · exact Or.inl (Or.inl (Or.inl ⟨hx,inside⟩))
    by_cases van : eval x q=0
    · exact Or.inl (Or.inl (Or.inr ⟨hx,van⟩))
    by_cases high : x ∈ T
    · exact Or.inl (Or.inr high)
    exact Or.inr ⟨⟨hx,inside,van⟩,high⟩)).weaken
  have grow := Real.rpow_le_rpow_of_exponent_le unit (show (n:ℝ)-2 ≤ n-2+η by linarith)
  calc
    _ ≤ a*B^((n:ℝ)-2+η)+b*B^((n:ℝ)-2+η)+c*B^((n:ℝ)-2+η)+d*B^((n:ℝ)-2+η) := by gcongr
    _ = _ := by ring

end DimensionGrowth
