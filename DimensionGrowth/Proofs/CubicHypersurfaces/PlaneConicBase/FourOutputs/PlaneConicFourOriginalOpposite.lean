/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourOpposite
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollResidueRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The count for a maximal linear singular component, opposite scalars in the original residue coordinates.
The Fourier transform is supported only on frequencies that vanish on
the vertex. The low-rank displacement set has the same codimension in
the original variables as in the effective quotient. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.PlaneConicFour

abbrev residualFamily {k : Type} [Field k] {n : ℕ} (F : Poly k n) :=
  singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base)

theorem originalOppositeRows (n : ℕ) (room : 8≤n) :
    let T := quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)
    ∃ b : ℕ, (∀ a∈T,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) ∧
      ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
        3<ringChar k → geoForm 3 F → residualFamily F → ψ≠1 →
        rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) T b 2 := by
  intro T
  obtain ⟨b,base⟩ := oppositeRows
  obtain ⟨d,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n b
  refine ⟨d,quotientFrequency_quarterExponent room _ (fun a ha ↦ (eightVariableOpposite_quarter a ha).trans_eq (by norm_num)),?_⟩
  rintro k _ _ F ψ char geo ⟨cod,shape⟩ nt
  obtain ⟨eff,G,L,onto,eq,geoG,model⟩ := SingleLineCubicScroll.residueQuotient _ char geo cod shape
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have effG : effective G=8 := (effective_baseChange (E:=Alg k) G).symm.trans
    ((surjectiveQuotient_effective P (geometricQuotient_surjective L onto) (F:=geometric F) (G:=geometric G)
      (fun x ↦ by rw [pull,eval_linearPullback])).symm.trans ((effective_baseChange (E:=Alg k) F).trans eff))
  have ker := surjectiveQuotient_vertex_of_effective L onto G eq eff
  rw [ker,eq]
  simpa only [Set.preimage_univ,SetLike.mem_coe,LinearMap.mem_ker] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num)
      (base k G ψ geoG.1 effG model nt (by omega))

/-- Both deleted endpoints use the same codimension-four exceptional
shift set, with a uniform complexity bound before the field is selected. -/
theorem originalLowSupport (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    3<ringChar k → geoForm 3 F → residualFamily F →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 4 := by
  obtain ⟨b,size⟩ := hessianRankLt_complexity n 3
  refine ⟨b,?_⟩
  rintro k _ _ F char geo ⟨cod,shape⟩ S
  obtain ⟨_,G,L,onto,eq,geoG,M,model,marked,noPlane⟩ := SingleLineCubicScroll.residueQuotient _ char geo cod shape
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  have low := (displacementRanks M marked noPlane (geometric G) (geoG.1.map _) model).1
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have homG : (geometric G).IsHomogeneous 3 := geoG.1.map _
  have loci : S=P ⁻¹' {h | (hessian (geometric G) h).rank≤2} := by
    ext h
    change (hessian (geometric F) h).rank≤2 ↔ _
    rw [pull,cubicHessian_rank_surjectivePullback P sur homG]
    rfl
  exact ⟨by simpa only [S,Nat.lt_succ_iff] using size (Alg k) (geometric F) (geo.1.map _),
    loci ▸ codimAtLeast_surjectivePreimage P sur low⟩

end DimensionGrowth.PlaneConicFour
