/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceSplitMemberCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRankTwoMembers
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRegularPencilCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements

/-! The original-box estimate for a small descended radical with
two directions modulo the vertex, including pencils of generic rank
two. The discarded tangent and the exceptional quadratic sections
are counted once on the original cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Rational points whose extensions lie in a geometric hyperplane
are contained in one proper rational hyperplane. On a geometrically
integral cubic they consequently have the uniform codimension-two
original-box estimate even when the initial hyperplane does not descend. -/
theorem cubic_geometricHyperplaneBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (H : Submodule (Alg K) (Vec (Alg K) n)) (B : ℝ),
      geoForm 3 F → finrank (Alg K) H+1=n → 1 ≤ B →
      CardBound {x ∈ zeroBox F B | extendVec (algebraMap K (Alg K)) x ∈ H} (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,hc,count⟩ := cubicHyperplane_zeroBox K n
  refine ⟨c,hc,?_⟩
  intro F H B geo dim big
  let T := rationalPart H
  have rank := Submodule.finrank_mono (baseSpace_rationalPart_le H)
  rw [baseSpace_finrank] at rank
  change finrank K T ≤ finrank (Alg K) H at rank
  have proper : T ≠ ⊤ := by
    intro eq
    rw [eq,finrank_top,finrank_fin_fun] at rank
    omega
  obtain ⟨f,nz,le⟩ := T.exists_le_ker_of_lt_top proper.lt_top
  have df := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [finrank_fin_fun] at df
  exact (count F f.ker B geo df big).subset (fun x hx ↦ ⟨hx.1,le (show x ∈ T from hx.2)⟩)

/-- An original cubic with eight effective variables and a descended
height-small quadratic radical two dimensions larger than its vertex.
The coefficient budget and absence of short vertex points are imposed
at the width of the counted integral box. -/
theorem fiveSpaceSmallRadical_pairFlagBox (lattice : Claim.latticeMinima) (divide : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A₀ η : ℝ)
    (one : 1 ≤ A₀) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)) (B : ℝ)
      (S H : Submodule (Alg K) (Vec (Alg K) n)) (r : ℕ), geoForm 3 F → effective F=8 →
      2 ≤ B → shortFree F B → coeffHeight F ≤ A₀*B^A₀ → finrank K A+6=n → planeHeight A ≤ A₀*B^2 →
      (A:Set _) ⊆ singularCone F → directionalRank F A=2 → normalFlag (geometric F) (baseSpace A) S H r → 0 < r →
      CardBound (zeroBox F B) (c*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨g,hg,regular⟩ := fiveSpaceSmallRadical_regularPencilCount lattice K n hn A₀ η one pos
  obtain ⟨q,hq,quadCut⟩ := cubicQuadric_zeroBox K n
  obtain ⟨t,ht,tangent⟩ := cubic_geometricHyperplaneBox K n
  obtain ⟨l,hl,nonsplit⟩ := smallRadical_nonsplitPolarImage lattice K n η pos
  obtain ⟨s,hs,split⟩ := smallRadical_splitMemberImage lattice divide K n (by omega) A₀ η one pos
  let d := max l s
  have hd : 0 < d := hl.trans_le (le_max_left ..)
  obtain ⟨j,hj,sum⟩ := fiveSpaceSmallRadicalPair_of_polarImages lattice K n hn A₀ d η one hd pos
  let C := max g (t+3*q+j)
  refine ⟨C,hg.trans_le (le_max_left ..),?_⟩
  intro F A B S H r geo eff big free coeff dim height sing two flag positive
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have power {e : ℝ} := Real.rpow_nonneg bp.le e
  by_cases high : ∃ h ∈ A, 3 ≤ effective (polar F h)
  · exact (regular F A B geo big free dim height sing two high).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) power)
  push Not at high
  obtain ⟨E,size,good,members⟩ := smallRadical_minorQuadrics geo.1 A (by decide : 0 < 2) two
    (eightVariableRadical_rankTwoMember geo.1 eff A dim)
  let lift := extendVec (n:=n) (algebraMap K (Alg K))
  let X := {x ∈ zeroBox F B | lift x ∉ H ∧ ∀ e ∈ E, eval x e≠0}
  let bad := {x ∈ zeroBox F B | ∃ e ∈ E, eval x e=0}
  let T := {x ∈ zeroBox F B | lift x ∈ H}
  let U := integralBoxSpan A ((2:ℝ)^finrank ℚ K*B)
  have tang : CardBound T (t*B^((n:ℝ)-2)) := tangent F H B geo flag.2.2.1 bo
  have exc : CardBound bad (3*(q*B^((n:ℝ)-2))) := by
    apply cardBound_of_set_cover (I:=(E:Set (Poly K n))) (a:=3)
      ⟨E.finite_toSet,by rw [Set.ncard_coe_finset]; exact_mod_cast size⟩
      bad (fun e ↦ {x ∈ zeroBox F B | eval x e.val=0})
    · rintro x ⟨hx,e,he,zero⟩
      exact ⟨⟨e,he⟩,hx,zero⟩
    · positivity
    · intro e
      exact quadCut F e.val B geo (good _ e.property).1 (good _ e.property).2 bo
  have rest : CardBound X (j*B^((n:ℝ)-2+η)) := by
    apply sum F A B X geo.1 bo free dim height sing (fun _ hx ↦ hx.1)
    intro h hh short nv
    have weight {i : ℝ} (under : i ≤ d) : i*planeHeight U*B^((n:ℝ)-finrank K U-2+η) ≤
        d*planeHeight U*B^((n:ℝ)-finrank K U-2+η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right under (Height.mulHeight_pos _).le) power
    rcases members h hh nv with rank | ⟨e,he,a,na,eq⟩
    · by_cases irr : Irreducible (polar F h)
      · exact (nonsplit F A U B X h geo.1 sing (integralBoxSpan_le ..) hh irr big (fun _ hx ↦ hx.1.1)).weaken
          (weight (le_max_left ..))
      obtain ⟨a,b,na,nb,factor,diff⟩ := rankTwoQuadric_distinctFactors (cubicPolar_homogeneous geo.1 h) nv irr rank
      have maximal (v : Vec K n) (hv : v ∈ A) : effective (polar F v) ≤ effective (polar F h) := by
        have cap := high v hv
        omega
      have count := split F A h a b B S H r geo big coeff sing two flag positive hh nv short factor na nb diff maximal
      exact (count.subset (S:=U.mkQ '' {x ∈ X | eval x (polar F h)=0})
        (Set.image_mono fun x hx ↦ ⟨hx.1.1,hx.1.2.1,hx.2⟩)).weaken (weight (le_max_right ..))
    · have empty : {x ∈ X | eval x (polar F h)=0}=∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        rintro x ⟨hx,van⟩
        rw [eq,smul_eq_C_mul,map_mul,eval_C] at van
        exact hx.2.2 e he ((mul_eq_zero.mp van).resolve_left na))
      rw [empty,Set.image_empty]
      exact ⟨Set.finite_empty,by
        rw [Set.ncard_empty,Nat.cast_zero]
        exact mul_nonneg (mul_nonneg hd.le (Height.mulHeight_pos _).le) power⟩
  have total := ((tang.union exc).union rest).subset (S:=zeroBox F B) (by
    intro x hx
    by_cases on : lift x ∈ H
    · exact Or.inl (Or.inl ⟨hx,on⟩)
    by_cases van : ∃ e ∈ E, eval x e=0
    · exact Or.inl (Or.inr ⟨hx,van⟩)
    · exact Or.inr ⟨hx,on,fun e he z ↦ van ⟨e,he,z⟩⟩)
  apply total.weaken
  have compare := Real.rpow_le_rpow_of_exponent_le bo (show (n:ℝ)-2 ≤ n-2+η by linarith)
  calc
    _ ≤ t*B^((n:ℝ)-2+η)+3*(q*B^((n:ℝ)-2+η))+j*B^((n:ℝ)-2+η) := by gcongr
    _ = (t+3*q+j)*B^((n:ℝ)-2+η) := by ring
    _ ≤ C*B^((n:ℝ)-2+η) := mul_le_mul_of_nonneg_right (le_max_right ..) power

end DimensionGrowth
