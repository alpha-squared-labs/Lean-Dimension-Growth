/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryBase
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeLayers
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Fourier rank support on the ordinary quadric ruling of the single-line count with surface
image. Both base conditions and the extra top condition count in the original joint sixteen
displacement and frequency parameters. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection

def stalkLayer {k : Type} [Field k] [Fintype k] {M : NormalForms (Alg k) 4 4} (B : SquareProjection M)
    (H : EtaleData) (T : Twists k 8 6 8) (ψ : AddChar k ℂ) (e i : ℕ) : Set (Vec (Alg k) (8+8)) :=
  {z ∈ segreStalkLayer H T ψ e i | front (n:=8) z∈B.ordinaryBase}

/-- Each degree on every surviving ordinary fibre meets the original
quarter-scale joint budget. In degrees five and six on a threefold fibre
the joint exceptional sets have codimensions at least four and six. -/
theorem fourierLayers (H : EtaleData) (source : Claim.fourierSupport H) (b : ℕ) :
    ∃ B' p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 4) (B : SquareProjection M) (T : Twists k 8 6 8) (ψ : AddChar k ℂ),
      (∀ y,T.domain y⊆twoEndpointFiber M (front (n:=4) y) (back (m:=4) y)) →
      (∀ y x,T.D y x=segreEndpointCoefficients M (front (n:=4) y) x) →
      ψ≠1 → T.size b → T.unit=1 → ∀ (e : Fin 5) (i : Fin 13),e.val≤3 →
      complexity (B.stalkLayer H T ψ e i) B' ∧ codimAtLeast (B.stalkLayer H T ψ e i) (segreNonoppositeRow (segreLayerRow e i)).2 := by
  obtain ⟨d,p,main⟩ := source b
  obtain ⟨a,base⟩ := ordinaryBase_size
  refine ⟨d+(16+a)+d*(16+a),max 3 p,?_⟩
  intro k _ _ large M B T ψ domain output nt size unit e i small
  let K := Alg k
  have char : 3<ringChar k := (le_max_left ..).trans_lt large
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero (by omega))
  let _ : NeZero (2:K) := ⟨two⟩
  have three' : (3:k)≠0 := fun zero ↦ (Nat.not_le.mpr char) (Nat.le_of_dvd (by decide : 0<3)
    ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by simpa using zero)))
  have three : (3:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr three'
  have finite : T.finiteFibres := by
    intro y w
    apply Set.Subsingleton.finite
    intro x hx x' hx'
    apply twoEndpointFiber_injOn M _ _ (domain y hx.1) (domain y hx'.1)
    exact (splitEndpointCoordinates K 4 4).symm.injective
      ((output y x).symm.trans (hx.2.trans (hx'.2.symm.trans (output y x'))))
  obtain ⟨cx,localBound⟩ := main k ((le_max_right ..).trans_lt large) 8 6 8 T ψ nt size (fun _ ↦ unit) finite e i
  let L := LinearMap.funLeft K K (Fin.castAdd 8 : Fin 8 → Fin (8+8))
  have cut : B.stalkLayer H T ψ e i=segreStalkLayer H T ψ e i∩L ⁻¹' B.ordinaryBase := rfl
  have bounded := cx.inter (complexity_linearPullback L (base K M B).1)
  refine ⟨cut ▸ bounded,?_⟩
  let E (y : Vec K 8) := {w : Vec K 8 | (affineDim (T.domain y)=e.val ∧ H.rank T.family ψ (Fin.append y w) i≠0) ∧ y∈B.ordinaryBase}
  change codimAtLeast (joint E) _
  have eSize : complexity (joint E) (d+(16+a)+d*(16+a)) := bounded
  let dF := if e.val=3 ∧ i.val=6 then 4 else min 8 (i.val-e.val)
  have result := segreJointCost B.ordinaryBase (base K M B).2 (by decide) (d:=dF)
    (by dsimp [dF];split <;> omega) E eSize (fun _ h ↦ h.choose_spec.2) (fun y hit ↦ by
      have grade : affineDim (T.domain y)=e.val := hit.choose_spec.1.1
      have hy : y∈B.ordinaryBase := hit.choose_spec.2
      have eq : E y={w | H.rank T.family ψ (Fin.append y w) i≠0} := by ext w;simp [E,grade,hy];rfl
      rw [eq]
      by_cases top : e.val=3 ∧ i.val=6
      · rw [show dF=4 from by simp [dF,top]]
        apply (localBound y grade).2 (by omega) 4
        intro C hC
        change 4≤finrank K (outputDirections (T.D y) C)
        rw [show T.D y=segreEndpointCoefficients M (front (n:=4) y) from funext (output y)]
        exact (B.ordinaryGeometry three y hy _ (domain y)).2 C (top.1 ▸ hC)
      · exact codim_subset Set.Subset.rfl (localBound y grade).1 (show dF ≤ i.val-e.val from
          by simp [dF,top]))
  exact codim_subset Set.Subset.rfl result ((by decide : ∀ (e : Fin 5) (i : Fin 13),e.val≤3 →
    (segreNonoppositeRow (segreLayerRow e i)).2≤2+(if e.val=3 ∧ i.val=6 then 4 else min 8 (i.val-e.val))) e i small)

end DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
