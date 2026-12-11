/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalFibre
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalDomain
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalFibre
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Freeze the full ordered geometric system only after applying Fourier
support to the ground-field universal family. The resulting joint supports
are measured in the original eight base and eight twisting coordinates. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll
open Universal
variable {k : Type} [Field k]

private theorem topJoint {k : Type} [Field k] [IsAlgClosed k] {b : ℕ} (A Z : Set (Vec k 8))
    (base : codimAtLeast A 2) (exceptional : codimAtLeast Z 3)
    (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (land : ∀ y,(E y).Nonempty → y∈A)
    (ordinary : ∀ y,(E y).Nonempty → codimAtLeast (E y) 3)
    (extra : ∀ y,(E y).Nonempty → y∉Z → codimAtLeast (E y) 4) :
    codimAtLeast (joint E) 6 := by
  let B := largeFibreLocus (m:=8) (n:=8) (joint E) 4
  have read (y : Vec k 8) : y∈B ↔ ¬dimAtMost (E y) (4:ℕ) := by
    have eq : {w | Fin.append y w∈joint E}=E y := by ext w;simp [joint,-Fin.natAdd_eq_addNat]
    change (¬dimAtMost _ (4:ℕ)) ↔ _
    rw [eq]
  obtain ⟨c,size⟩ := largeFibreLocus_complexity 8 8 b 4
  have sc : complexity B c := size k _ cx
  obtain ⟨d,cc⟩ := constructibleComplement_bound 8 c
  have first := segreJointCut (a:=6) (d:=4) E cx Bᶜ _ (cc k B sc)
    (segreDim_of_codim base) (fun y hit _ ↦ land y hit)
    (fun y _ out ↦ by_contra fun h ↦ out ((read y).mpr h))
  have second := segreJointCut (a:=5) (d:=5) E cx B _ sc (segreDim_of_codim exceptional)
    (fun y hit inside ↦ by
      by_contra prop
      apply (read y).mp inside
      exact segreDim_of_codim (extra y hit prop))
    (fun y hit _ ↦ segreDim_of_codim (ordinary y hit))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=10) (dimAtMost_subset ?_ (dimAtMost_union first second))⟩
  intro z hz
  by_cases h : front (n:=8) z∈B
  · exact Or.inr ⟨hz,h⟩
  · exact Or.inl ⟨hz,h⟩

def originalStalkLayer (H : EtaleData) [Fintype k] (M : NormalForms (Alg k) 4 4)
    (E : Endpoint k 8 4 4) (ψ : AddChar k ℂ) (e i : ℕ) : Set (Vec (Alg k) 16) :=
  joint fun z ↦ {w | affineDim (retainedDomain M E z)=e ∧ H.rank (originalPhase M E z w) ψ 0 i≠0}

theorem universalMaskedLayers (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (a : ℕ) :
    ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k →
    ∀ (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4), M.singleLineCubicImage → complexity E.openSet a →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      (∀ (e : Fin 4) (i : Fin 13),complexity (originalStalkLayer H M E ψ e i) B ∧
        codimAtLeast (originalStalkLayer H M E ψ e i) (segreNonoppositeRow (segreLayerRow e.castSucc i)).2) ∧
      ∀ (e : Fin 4) z,affineDim (retainedDomain M E z)=e.val → ∀ (w : Vec (Alg k) 8) (i : ℕ), 11 < i →
        H.rank (originalPhase M E z w) ψ 0 i=0 := by
  obtain ⟨A,size⟩ := Universal.template_size a
  obtain ⟨B,p,bounds⟩ := Twists.geometricTwist_support H fourier fibre baseCount 6 8 A 4
  refine ⟨coeffCount+(8+8)+B,p,?_⟩
  intro k _ _ _ _ high M E D openSize ψ nt
  let K := Alg k
  obtain ⟨c,read⟩ := Universal.quadraticParameters M
  let C := Fin.append c (SingleLineRankOneQuadric.maskParameters E)
  let U := Universal.template E.openSet
  let P := twoEndpointResidualPolynomial M
  let Q := rename (Twists.dropCoefficients coeffCount 8 6) P
  have use := bounds k high U ψ nt (size k E openSize) (Universal.template_finite E.openSet) Q
    ((totalDegree_rename_le ..).trans (twoEndpointPolynomial_degrees M).1)
  have dom (z) : U.domain (Fin.append C z)=retainedDomain M E z := (frozen M E c read z).1
  have phase (z w) : U.geometricTwist Q (Fin.append C z) w=originalPhase M E z w := frozen_phase M E c read z w
  constructor
  · intro e i
    obtain ⟨cx,localBound⟩ := use e i
    let W (z : Vec K 8) := {w : Vec K 8 | H.rank (originalPhase M E z w) ψ 0 i≠0}
    let S (z : Vec K 8) := {w : Vec K 8 | affineDim (retainedDomain M E z)=e.val ∧ w∈W z}
    have full := Twists.joint_slice_complexity (p:=8) (m:=8) _ cx C
    simp only [dom,phase] at full
    have grade (z) (hit : (S z).Nonempty) : affineDim (retainedDomain M E z)=e.val := hit.choose_spec.1
    have eq (z) (hit : (S z).Nonempty) : S z=W z := by ext w;exact and_iff_right (grade z hit)
    have sub (z) : retainedDomain M E z ⊆ twoEndpointFiber M (front (n:=4) z) (back (m:=4) z) := fun _ h ↦ h.1
    have base (z) (hit : (S z).Nonempty) :
        (e.val : WithBot ℕ∞) ≤ affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z)) :=
      (grade z hit).symm.le.trans (affineDim_mono (sub z))
    have large := largeEndpoints_codim D
    obtain ⟨Z,cost,gain⟩ := topDirections (NeZero.ne _) D
    have ordinary (z) (hit : (S z).Nonempty) : codimAtLeast (S z) (i.val-e.val) := by
      have f := localBound (Fin.append C z) ((dom z) ▸ grade z hit)
      simp only [phase] at f
      rw [eq z hit];exact f.1
    refine ⟨full,?_⟩
    change codimAtLeast (joint S) _
    by_cases exc : e.val=3 ∧ i.val=6
    · obtain rfl : e=3 := Fin.ext exc.1
      obtain rfl : i=6 := Fin.ext exc.2
      apply topJoint _ Z large cost S full (fun z hit ↦ base z hit) ordinary
      intro z hit off
      have f := localBound (Fin.append C z) ((dom z) ▸ grade z hit)
      simp only [phase,dom] at f
      rw [eq z hit]
      apply f.2 rfl 4
      intro X top
      change 4≤finrank K (outputDirections (U.D (Fin.append C z)) X)
      rw [funext ((frozen M E c read z).2)]
      have replace : Fin.append (front (m:=4) (n:=4) z) (back (m:=4) (n:=4) z)=z := Fin.append_castAdd_natAdd
      exact gain (front (n:=4) z) (back (m:=4) z) ((congrArg (fun y ↦ y∉Z) replace).mpr off) _ X (sub z) top
    have bnd : codimAtLeast {z : Vec K 8 | e.val≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))}
        (segreBaseCost e.castSucc) := by
      fin_cases e
      all_goals first | exact large | exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 8)⟩
    have cut := segreJointCost _ bnd ((by decide : ∀ g : Fin 4,segreBaseCost g.castSucc≤8) e)
      (d:=min 8 (i.val-e.val)) (min_le_left ..) S full base
      (fun z hit ↦ codim_subset Set.Subset.rfl (ordinary z hit) (min_le_right ..))
    exact codim_subset Set.Subset.rfl cut (segreOrdinaryComparison e.castSucc i exc (by have := e.isLt;simp;omega))
  · intro e z dim w i late
    have cod := ((use e i).2 (Fin.append C z) ((dom z) ▸ dim)).1
    simp only [phase] at cod
    rcases cod with empty | ⟨small,_⟩
    · by_contra nz; exact Set.eq_empty_iff_forall_notMem.mp empty w nz
    · have := e.isLt;omega

end DimensionGrowth.SingleLineCubicScroll
