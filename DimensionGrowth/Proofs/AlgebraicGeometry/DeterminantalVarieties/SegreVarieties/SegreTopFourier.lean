/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The top-cohomology supports for the nonopposite trilinear
correlations in `Claim.ternaryQuadricsOrRankOneSection`, including bounded quadratic Kummer twists. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

def trilinearTopStalkSupport {k : Type} [Field k] [Fintype k] (H : EtaleData) (T : Twists k 8 6 8)
    (ψ : AddChar k ℂ) (e : ℕ) : Set (Vec (Alg k) (8+8)) :=
  joint (fun y ↦ {w | affineDim (T.domain y)=e ∧ H.rank T.family ψ (Fin.append y w) (2*e)≠0})

/-- The `Claim.fourierSupport` support theorem for the same realization supplies joint
codimension six in degree six and eleven in degree eight, with uniform
complexity in the coefficients. The two Fourier blocks are the actual
original directions on the endpoint fibre and either Kummer convention
is allowed. -/
theorem trilinear_topFourierSupports (H : EtaleData) (twisted : Bool) (support : supportStatement H twisted)
    (b : ℕ) : ∃ B p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : NormalForms (Alg k) 4 4) (T : Twists k 8 6 8) (ψ : AddChar k ℂ),
      (∀ x,M.mapValue x=segreFourValues x) →
      (∀ y,T.domain y=twoEndpointFiber M (front (n:=4) y) (back (m:=4) y)) →
      (∀ y x,T.D y x=segreEndpointCoefficients M (front (n:=4) y) x) →
      ψ≠1 → T.size b → (twisted=false → T.unit=1) →
      complexity (trilinearTopStalkSupport H T ψ 3) B ∧ codimAtLeast (trilinearTopStalkSupport H T ψ 3) 6 ∧
      complexity (trilinearTopStalkSupport H T ψ 4) B ∧ codimAtLeast (trilinearTopStalkSupport H T ψ 4) 11 := by
  obtain ⟨B,p,source⟩ := support b
  refine ⟨B,max 3 p,?_⟩
  intro k _ _ large M T ψ tensor domain output nt size unit
  let K := Alg k
  let ι := algebraMap k K
  have char : 3<ringChar k := (le_max_left ..).trans_lt large
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr (Ring.two_ne_zero (by omega))
  have three' : (3:k)≠0 := fun zero ↦ (Nat.not_le.mpr char) (Nat.le_of_dvd (by decide : 0<3)
    ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by simpa using zero)))
  have three : (3:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr three'
  have finite : T.finiteFibres := by
    intro y w
    apply Set.Subsingleton.finite
    intro x hx x' hx'
    apply twoEndpointFiber_injOn M (front (n:=4) y) (back (m:=4) y) ((domain y) ▸ hx.1) ((domain y) ▸ hx'.1)
    have eq := (output y x).symm.trans (hx.2.trans (hx'.2.symm.trans (output y x')))
    exact (splitEndpointCoordinates K 4 4).symm.injective eq
  let E (e : ℕ) (y : Vec K 8) := {w : Vec K 8 | affineDim (T.domain y)=e ∧ H.rank T.family ψ (Fin.append y w) (2*e)≠0}
  let A (e : ℕ) (y : Vec K 8) := {w : Vec K 8 | H.rank T.family ψ (Fin.append y w) (2*e)≠0}
  have grade (e : ℕ) (y : Vec K 8) (hit : (E e y).Nonempty) : affineDim (T.domain y)=e := hit.choose_spec.1
  have base (e : ℕ) (y : Vec K 8) (hit : (E e y).Nonempty) :
      affineDim (twoEndpointFiber M (front (n:=4) y) (back (m:=4) y))=e :=
    (congrArg affineDim (domain y)).symm.trans (grade e y hit)
  have eqE (e : ℕ) (y : Vec K 8) (hit : (E e y).Nonempty) : E e y=A e y := by ext w; simp [E,A,grade e y hit]
  have data (e : ℕ) := source k ((le_max_right 3 p).trans_lt large) 8 6 8 T ψ nt size unit finite e (2*e)
  refine ⟨(data 3).1,trilinear_topThree_jointCodim M tensor (E 3) (data 3).1 (base 3) ?_ ?_,(data 4).1,
    trilinear_topFour_jointCodim M tensor (E 4) (data 4).1 (base 4) ?_⟩
  · intro y hit
    rw [eqE 3 y hit]
    exact ((data 3).2 y (grade 3 y hit)).1
  · intro y hit nz independent
    rw [eqE 3 y hit]
    apply ((data 3).2 y (grade 3 y hit)).2 rfl 4
    intro C top
    change 4≤finrank K (outputDirections (T.D y) C)
    rw [show T.D y=segreEndpointCoefficients M (front (n:=4) y) from funext (output y)]
    exact trilinear_threeDimensional_independentSpan M tensor two three _ _ nz independent (base 3 y hit).ge C
      ((domain y) ▸ top)
  · intro y hit
    rw [eqE 4 y hit]
    apply ((data 4).2 y (grade 4 y hit)).2 rfl 5
    intro C top
    change 5≤finrank K (outputDirections (T.D y) C)
    rw [show T.D y=segreEndpointCoefficients M (front (n:=4) y) from funext (output y)]
    exact trilinear_fourDimensional_topSpan M tensor two _ _ (base 4 y hit).ge C ((domain y) ▸ top)

/-- Both joint support estimates survive the linear frame which reads
the displacement and the frequency in the original eight variables. -/
theorem trilinear_topFourier_originalFrame {k : Type} [Field k] [Fintype k] (H : EtaleData) (T : Twists k 8 6 8)
    (ψ : AddChar k ℂ) (frame : Vec (Alg k) 8 ≃ₗ[Alg k] (Vec (Alg k) 4 × Vec (Alg k) 4)) (e j B : ℕ)
    (size : complexity (trilinearTopStalkSupport H T ψ e) B) (cod : codimAtLeast (trilinearTopStalkSupport H T ψ e) j) :
    complexity (normalPair_twistFrame frame ⁻¹' trilinearTopStalkSupport H T ψ e) (16+B) ∧
      codimAtLeast (normalPair_twistFrame frame ⁻¹' trilinearTopStalkSupport H T ψ e) j :=
  ⟨complexity_linearPullback (normalPair_twistFrame frame).toLinearMap size,
    codimAtLeast_surjectivePreimage _ (normalPair_twistFrame frame).surjective cod⟩

end DimensionGrowth
