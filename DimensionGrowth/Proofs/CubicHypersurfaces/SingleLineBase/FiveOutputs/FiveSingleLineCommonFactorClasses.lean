/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenBinaryClasses
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitTraceWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitPolarCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! Common-factor difference classes when the second normal is determined
by its restriction to the first hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem linearProduct_effective {k : Type} [Field k] [Infinite k] {n : ℕ} (a b : Vec k n) :
    effective (linForm a*linForm b)≤2 := by
  let L := (Matrix.of ![a,b]).mulVecLin
  let Q : Poly k 2 := X 0*X 1
  have eq : linForm a*linForm b=linearPullback L Q := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback]
    have val (v : Vec k n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
    simp only [Q,map_mul,eval_X,val]
    rfl
  exact eq ▸ effective_pullback_le L Q

private theorem linearProduct_rankTwo {k : Type} [Field k] [CharZero k] {n : ℕ} {Q : Poly k n}
    (hom : Q.IsHomogeneous 2) (a b : Vec k n) (na : a≠0) (nb : b≠0) (factor : Q=linForm a*linForm b)
    (diff : (dotProductEquiv k _ a).ker≠(dotProductEquiv k _ b).ker) : 2≤effective Q := by
  let H := (dotProductEquiv k _ a).ker
  let W := (dotProductEquiv k _ b).ker
  let M := quadricHessian k n Q
  have dim (u : Vec k n) (nz : u≠0) : finrank k (dotProductEquiv k _ u).ker+1=n := by
    simpa only [finrank_fin_fun] using (dotProductEquiv k _ u).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
  have hd : finrank k H+1=n := dim a na
  have wd : finrank k W+1=n := dim b nb
  have cross : ¬H≤W := fun le ↦ diff (Submodule.eq_of_le_of_finrank_eq le (show finrank k H=finrank k W by omega))
  have strict : H⊓W<H := lt_of_le_of_ne inf_le_left fun eq ↦ cross (eq ▸ (inf_le_right : H⊓W≤W))
  have ker : M.mulVecLin.ker≤H⊓W := fun _ hx ↦ splitQuadric_kernelInFactors hom na nb factor hx
  have kr := lt_of_le_of_lt (Submodule.finrank_mono ker) (Submodule.finrank_lt_finrank_of_lt strict)
  have rank := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at rank
  change M.rank+finrank k M.mulVecLin.ker=n at rank
  have er : M.rank=effective Q := quadricHessian_rank_effective hom
  omega

/-- If restriction of the residual normal space to H is injective, discard
at most three original hyperplanes and H itself. Every remaining actual
nonvertex difference has a nonzero cubic trace on its pair of factors. -/
theorem commonFactor_injectiveClassPoints (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3≤n)
    (D η : ℝ) (one : 1≤D) (pos : 0<η) : ∃ C>(0:ℝ),∀ (F : Poly K n)
      (S V : Submodule K (Vec K n)) (a : Vec K n) (L : V →ₗ[K] Vec K n) (B : ℝ) (X : Set (Vec K n)),
      geoForm 3 F → 2≤B → shortFree F B → coeffHeight F≤D*B^D → X⊆zeroBox F B →
      (S:Set _)⊆singularCone F → 2≤finrank K S → planeHeight S≤D*B^(finrank K S-2) → V≤S → a≠0 →
      (∀ h : V,polar F h.val=linForm a*linForm (L h)) →
      (∀ b∈L.range,(∀ x∈(dotProductEquiv K _ a).ker,b ⬝ᵥ x=0) → b=0) →
      CardBound (polarClassPointsIn S V X) (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨p,hp,properCount⟩ := smallRadical_splitPolarProperImage latticeMinima divisibilityOnFlag K n (by omega) D η one pos
  obtain ⟨i,hi,reps⟩ := pencilRoot_singletons K n D η one pos
  obtain ⟨g,hg,differences⟩ := shortPolarClassDifferences_of_injectiveSubsets latticeMinima K n i p η hi hp
  obtain ⟨d,hd,hyperplane⟩ := cubicHyperplane_zeroBox K n
  refine ⟨4*d+g,by positivity,?_⟩
  intro F S V a L B X geo big free fh box sing rank price sub na factor inject
  let H := (dotProductEquiv K _ a).ker
  have dH : finrank K H+1=n := by simpa [H] using
    (dotProductEquiv K _ a).finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr na)
  obtain ⟨E,num,codim,detect⟩ := rankZero_finitelyManyPolarHyperplanes hn F geo.1 H L.range dH
    (cubic_proper_on_hyperplane geo H dH) L.range.subtype (fun b van ↦ Subtype.ext (inject b b.property van))
  let Z := polarClassPointsIn S V X
  let Y := {x∈Z | x∉H ∧ ∀ J∈E,x∉J}
  let bad := {x∈zeroBox F B | ∃ J∈E,x∈J}
  have bo : 1≤B := by linarith
  have cap : CardBound bad (3*(d*B^((n:ℝ)-2))) := by
    apply cardBound_of_set_cover num bad (fun j ↦ {x∈zeroBox F B | x∈j.val})
    · rintro x ⟨hx,j,hj,mem⟩;exact ⟨⟨j,hj⟩,hx,mem⟩
    · positivity
    · intro j;exact hyperplane F j B geo (codim _ j.property) bo
  let keep (h : Vec K n) := h∉vertex F ∧ ∃ x∈Y,eval x (polar F h)=0
  have remaining : CardBound Y (g*B^((n:ℝ)-2+η)) := by
    apply differences F S V B Y keep geo.1 bo free sing sub (fun _ hx ↦ box hx.1.1)
    · intro T small inj;exact reps S B T bo rank price (fun _ hx ↦ (box (small hx).1.1).1) inj
    · intro x hx y hy same nv
      refine ⟨hy.1.2 (Submodule.subset_span ⟨x,⟨hx.1.1,?_⟩,rfl⟩),nv,y,hy,
        smallRadical_actualPolar geo.1 (box hx.1.1).2 (box hy.1.1).2 (sing same)⟩
      apply sub_eq_zero.mp;rw [←map_sub];exact (Submodule.Quotient.mk_eq_zero S).mpr same
    · rintro h hv short ⟨nv,x,hx,van⟩
      let u : V := ⟨h,hv⟩
      let b := L u
      let J := (dotProductEquiv K _ b).ker
      have eq : polar F h=linForm a*linForm b := factor u
      have nb : b≠0 := fun z ↦ nv (by change polar F h=0;rw [eq,z];simp [linForm])
      have val (v : Vec K n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
      rw [eq,map_mul,val,val] at van
      have inJ : x∈J := (mul_eq_zero.mp van).resolve_left hx.2.1
      have diff : H≠J := fun e ↦ hx.2.1 (e ▸ inJ)
      have proper : ∃ z∈J⊓H,eval z F≠0 := by
        by_contra! no
        let v : L.range := ⟨b,u,rfl⟩
        have nv' : v≠0 := fun e ↦ nb (congrArg Subtype.val e)
        exact hx.2.2 J (detect v nv' no) inJ
      have maxrank (v : Vec K n) (hv : v∈V) : effective (polar F v)≤effective (polar F h) := by
        rw [factor ⟨v,hv⟩]
        exact (linearProduct_effective a (L ⟨v,hv⟩)).trans (linearProduct_rankTwo (cubicPolar_homogeneous geo.1 h) a b na nb eq diff)
      have counted := properCount F V h a b B geo.1 big fh (fun _ hv ↦ sing (sub hv)) hv short nv eq na nb maxrank diff
        (by rw [inf_comm];exact proper)
      exact counted.subset (Set.image_mono fun _ hp ↦ ⟨box hp.1.1.1,hp.2⟩)
  have all := (((hyperplane F H B geo dH bo).union cap).union remaining).subset (S:=Z) (by
    intro x hx
    by_cases atH : x∈H
    · exact Or.inl (Or.inl ⟨box hx.1,atH⟩)
    by_cases badPt : ∃ J∈E,x∈J
    · exact Or.inl (Or.inr ⟨box hx.1,badPt⟩)
    exact Or.inr ⟨hx,atH,fun J hJ mem ↦ badPt ⟨J,hJ,mem⟩⟩)
  apply all.weaken
  have pow := Real.rpow_le_rpow_of_exponent_le bo (show (n:ℝ)-2≤n-2+η by linarith)
  calc d*B^((n:ℝ)-2)+3*(d*B^((n:ℝ)-2))+g*B^((n:ℝ)-2+η)
       = 4*d*B^((n:ℝ)-2)+g*B^((n:ℝ)-2+η) := by ring
    _ ≤ 4*d*B^((n:ℝ)-2+η)+g*B^((n:ℝ)-2+η) := by gcongr
    _ = _ := (add_mul ..).symm

end DimensionGrowth
