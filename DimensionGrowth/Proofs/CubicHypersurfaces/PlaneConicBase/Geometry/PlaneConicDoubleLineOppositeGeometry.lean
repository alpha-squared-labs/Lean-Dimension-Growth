/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOppositeStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLinePolarCondition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension

/-! Geometric strata on the actual nine-variable residue quotient.
For a double line the additional polar equation is constructed anew over
the algebraic closure of the residue field, using its singular codimension. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- The two hypotheses under which the quarter-scale rank estimates hold. -/
inductive PlaneConicFiveRankCase
  | rankAtLeastTwo
  | singularCodimThree

@[expose] def PlaneConicFiveRankCase.minimumRank : PlaneConicFiveRankCase → ℕ
  | .rankAtLeastTwo => 2
  | .singularCodimThree => 1

/-- The rank-one argument uses the singular codimension of the reduced cubic. -/
@[expose] def PlaneConicFiveRankCase.withCodim {k : Type} [Field k] {n : ℕ}
    (s : PlaneConicFiveRankCase) (F : Poly k n) (P : Prop) : Prop :=
  match s with
  | .rankAtLeastTwo => P
  | .singularCodimThree => singularCodim F 3 ∧ P

abbrev PlaneConicFiveRankCase.marked {k : Type} [Field k] {n : ℕ}
    (s : PlaneConicFiveRankCase) (F : Poly k n) :=
  s.withCodim F (geomNormal F 4 5 (fun M ↦ M.vanishesOnPlaneConic s.minimumRank))

abbrev PlaneConicFiveRankCase.standard {k : Type} [Field k] (s : PlaneConicFiveRankCase) (F : Poly k 9) :=
  s.withCodim F (geomNormal F 4 5 (fun M ↦ ∃ A : Mat (Alg k) 3, A.IsSymm ∧ s.minimumRank≤A.rank ∧
    ∀ p,M.mapValue p=planeConicFiveValues A p))

theorem PlaneConicFiveRankCase.data {k : Type} [Field k] {n : ℕ} (s : PlaneConicFiveRankCase)
    {F : Poly k n} {P : Prop} (h : s.withCodim F P) : P ∧ (2≤s.minimumRank ∨ singularCodim F 3) := by
  cases s with
  | rankAtLeastTwo => exact ⟨h,Or.inl le_rfl⟩
  | singularCodimThree => exact ⟨h.2,Or.inr h.1⟩

/-- Over each good residue field the geometric low rank loci have the
quarter-scale codimensions, even when the conic is a double line. -/
theorem planeConicFive_standardOppositeGeometry (s : PlaneConicFiveRankCase) {k : Type} [Field k]
    (G : Poly k 9) (char : 3<ringChar k) (hom : G.IsHomogeneous 3) (model : s.standard G) :
    codimAtLeast {h | (hessian (geometric G) h).rank≤2} 4 ∧
      codimAtLeast {h | (hessian (geometric G) h).rank≤4} 1 := by
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp zero))
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (show (2:k)≠0 from nz 2 (by decide) (by decide))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (show (3:k)≠0 from nz 3 (by decide) (by decide))⟩
  obtain ⟨⟨M,⟨L,onto,form⟩,A,sym,rank,out⟩,condition⟩ := s.data model
  have dim : finrank (Alg k) (Vec (Alg k) 9)=finrank (Alg k) (Vec (Alg k) 5 × Vec (Alg k) 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  by_cases two : 2≤A.rank
  · exact planeConicFive_polarStrata M A sym two out _ (hom.map _) e form
  have pos : 1≤s.minimumRank := by cases s <;> decide
  have one : A.rank=1 := by omega
  obtain ⟨d,dimension,arith⟩ := condition.resolve_left (fun h ↦ two (h.trans rank))
  obtain rfl : d=5 := by omega
  have polar := planeConicDoubleLine_polarCondition M A sym one out _ (hom.map _) e form
    (dimAtMost_of_affineDim_le _ dimension.le)
  exact planeConicFive_polarStrata_of_condition M A sym (pos.trans rank) (Or.inr polar) out _ (hom.map _) e form

end DimensionGrowth
