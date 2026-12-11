/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseEndpointRemainder
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! The original displacement and frequency form a linear frame (p,v,c,l).
On the base of dimension five, the exceptional twists cost three more
conditions. All codimensions persist in the original coordinates. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

def normalPair_twistFrame {k : Type} [Field k] {f t n : ℕ} (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) :
    Vec k (n+n) ≃ₗ[k] Vec k ((t+f)+(f+t)) := by
  let E := endpointDualCoordinates e
  let J := e.trans (LinearEquiv.prodComm k (Vec k f) (Vec k t))
  let V := LinearEquiv.prodProdProdComm k (Vec k t) (Vec k f) (Vec k f) (Vec k t)
  let pair := (splitEndpointCoordinates k t f).symm.prodCongr (splitEndpointCoordinates k f t).symm
  exact ((((splitEndpointCoordinates k n n).trans (J.prodCongr E)).trans V).trans pair).trans
    (splitEndpointCoordinates k (t+f) (f+t)).symm

theorem normalPair_twistFrame_apply {k : Type} [Field k] {f t n : ℕ} (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (z : Vec k (n+n)) : normalPair_twistFrame e z=
      Fin.append (Fin.append (e (front z)).2 (normalCovector e (back z)))
        (Fin.append (e (front z)).1 (tangentCovector e (back z))) := by
  unfold normalPair_twistFrame
  rfl

theorem codimAtLeast_surjectivePreimage {k : Type} [Field k] [IsAlgClosed k] {n m j : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) {S : Set (Vec k m)} (cod : codimAtLeast S j) :
    codimAtLeast (L ⁻¹' S) j := by
  rcases cod with empty | ⟨cap,bound⟩
  · exact Or.inl (by rw [empty,Set.preimage_empty])
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  refine Or.inr ⟨by omega,?_⟩
  rw [affineDim_surjection_preimage L onto]
  exact (add_le_add_left bound _).trans_eq (by rw [←Nat.cast_add,show m-j+finrank k L.ker=n-j by omega])

@[expose] def finiteBaseTwistExceptional {k : Type} [Field k] (M : NormalForms k 4 6)
    (E : Vec k 10 → Set (Vec k 10)) : Set (Vec k 20) :=
  {z | back (m:=10) (n:=10) z∈E (front (m:=10) (n:=10) z) ∧ front (m:=10) (n:=10) z∈twoEndpointStratum M 3}

/-- Under the hypotheses of `Claim.finiteBaseSixOutputs`, the three-dimensional endpoint fibres
cost five conditions on the original ten displacement and output parameters. -/
theorem finiteBase_threeEndpoint_codim {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 4 6)
    (base : M.base.Finite) (gen : M.genericallyFinite) : codimAtLeast (twoEndpointStratum M 3) 5 := by
  have big := quaternaryEndpoints_threeDimensional_codim M gen (fun y _ ↦
    affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M base y))
  have sub : twoEndpointStratum M 3⊆{y : Vec k (4+6) | affineDim (twoEndpointFiber M (front y) (back y))=3} :=
    fun _ h ↦ h.2
  rcases big with empty | ⟨cap,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  exact Or.inr ⟨cap,(affineDim_mono sub).trans dim⟩

/-- A bounded-complexity exceptional locus on the entire (p,v,c,l)
space, with codimension at least eight once the base costs five conditions. -/
theorem finiteBaseTwistExceptional_support_of_codim (b : ℕ) :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 6) (E : Vec k 10 → Set (Vec k 10)),
      codimAtLeast (twoEndpointStratum M 3) 5 → complexity (joint E) b →
      (∀ y,affineDim (twoEndpointFiber M (front y) (back y))=3 → codimAtLeast (E y) 3) →
      complexity (finiteBaseTwistExceptional M E) d ∧ codimAtLeast (finiteBaseTwistExceptional M E) 8 := by
  obtain ⟨a,baseRank⟩ := twoEndpointStratum_complexity 4 6 3
  refine ⟨b+(20+a)+b*(20+a),?_⟩
  intro k _ _ M E cod exComplex exCod
  let L := LinearMap.funLeft k k (Fin.castAdd 10 : Fin 10 → Fin 20)
  let T := twoEndpointStratum M 3
  have size : complexity (finiteBaseTwistExceptional M E) _ := exComplex.inter (complexity_linearPullback L (baseRank k M))
  have small : dimAtMost T 5 := by
    rcases cod with empty | ⟨_,cap⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ cap
  refine ⟨size,Or.inr ⟨by decide,?_⟩⟩
  apply affineDim_le_of_dimAtMost (d:=12)
  apply incidence_dimension_over_head (m:=10) (n:=10) (a:=5) (d:=7) (finiteBaseTwistExceptional M E)
    size T small (fun _ h ↦ h.2)
  intro y
  by_cases hit : y∈T
  · refine dimAtMost_subset (T:=E y) ?_ ?_
    · intro u hu
      have z := hu.1
      change back (Fin.append y u)∈E (front (Fin.append y u)) at z
      rwa [show back (Fin.append y u)=u from funext (Fin.append_right y u),
        show front (Fin.append y u)=y from funext (Fin.append_left y u)] at z
    rcases exCod y hit.2 with empty | ⟨_,cap⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ cap
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ hit
      ((show front (Fin.append y u)=y from funext (Fin.append_left y u)) ▸ hu.2))

theorem finiteBaseTwistExceptional_support (b : ℕ) :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 6) (E : Vec k 10 → Set (Vec k 10)),
      M.base.Finite → M.genericallyFinite → complexity (joint E) b →
      (∀ y,affineDim (twoEndpointFiber M (front y) (back y))=3 → codimAtLeast (E y) 3) →
      complexity (finiteBaseTwistExceptional M E) d ∧ codimAtLeast (finiteBaseTwistExceptional M E) 8 := by
  obtain ⟨d,apply⟩ := finiteBaseTwistExceptional_support_of_codim b
  exact ⟨d,fun k _ _ M E base gen ↦ apply k M E (finiteBase_threeEndpoint_codim M base gen)⟩

end DimensionGrowth
