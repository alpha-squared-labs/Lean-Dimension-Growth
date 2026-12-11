/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! Fourier support for a fixed geometric residual polynomial, over the
original residue field and in its original dual frequencies. -/

@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

def Phase.geometricFibre {k : Type} [Field k] {r n : ℕ} (A : Phase k r n) (z : Vec (Alg k) r) :
    Phase k 0 n where
  domain _ := A.domain z
  value _ := A.value z
  unit _ := A.unit z

/-- Proper base change for geometric stalks in the form used here.
Only ranks are compared. The parameter and all coefficients may lie in
the algebraic closure, and the same additive character is used throughout. -/
def GeometricFibreRanks (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (r n : ℕ) (A : Phase k r n) (ψ : AddChar k ℂ)
    (z : Vec (Alg k) r) (i : ℕ), H.rank A ψ z i = H.rank (A.geometricFibre z) ψ 0 i

namespace Twists

def geometricTwist {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m)
    (P : Poly (Alg k) (p+n)) (z : Vec (Alg k) p) (w : Vec (Alg k) m) : Phase k 0 n where
  domain _ := T.domain z
  value _ x := eval (Fin.append z x) P + dot w (T.D z x)

theorem phaseParameters_fibre {k : Type} [Field k] {p n m d : ℕ} (T : Twists k p n m)
    (P : Poly (Alg k) (p+n)) (degree : P.totalDegree≤d) (z : Vec (Alg k) p) (w : Vec (Alg k) m) :
    (T.withPhaseParameters d).family.geometricFibre (Fin.append (Fin.append (polynomialParameters d P) z) w) =
      T.geometricTwist P z w := by
  let c := polynomialParameters d P
  have a : front (n:=m) (Fin.append (Fin.append c z) w) = Fin.append c z := funext (Fin.append_left _ _)
  have b : back (m:=phaseCoefficientCount (p+n) d) (Fin.append c z) = z := funext (Fin.append_right _ _)
  simp only [Phase.geometricFibre,geometricTwist,Phase.mk.injEq]
  refine ⟨?_,funext fun _ ↦ funext (T.withPhaseParameters_value P degree z w),?_⟩
  · change (fun _ : Vec (Alg k) 0 ↦ T.domain (back (front (Fin.append (Fin.append c z) w)))) = _
    rw [a,b]
  · funext _ x
    simp [family,withPhaseParameters,geometric]

private theorem joint_slice_complexity {K : Type} [Field K] {N p m b : ℕ}
    (S : Vec K (N+p) → Set (Vec K m)) (cx : complexity (joint S) b) (c : Vec K N) :
    complexity (joint fun z ↦ S (Fin.append c z)) ((N+(p+m))+b) := by
  let indices : Fin ((N+p)+m) → Fin (N+(p+m)) := Fin.addCases
    (Fin.addCases (Fin.castAdd (p+m)) (fun i ↦ (i.castAdd m).natAdd N))
    (fun j ↦ (j.natAdd p).natAdd N)
  let J := LinearMap.funLeft K K indices
  have read (y) : J (Fin.append c y) = Fin.append (Fin.append c (front (n:=m) y)) (back (m:=p) y) := by
    funext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp [J,indices,front,-Fin.natAdd_eq_addNat]
    | right i => simp [J,indices,back,-Fin.natAdd_eq_addNat]
  convert (complexity_linearPullback J cx).fibre c using 1
  ext y
  change back y ∈ S (Fin.append c (front y)) ↔ J (Fin.append c y) ∈ joint S
  rw [read]
  change _ ↔ back (Fin.append (Fin.append c (front y)) (back y)) ∈ S (front (Fin.append (Fin.append c (front y)) (back y)))
  rw [show back (Fin.append (Fin.append c (front (n:=m) y)) (back (m:=p) y)) = back y from funext (Fin.append_right _ _),
    show front (Fin.append (Fin.append c (front (n:=m) y)) (back (m:=p) y)) = Fin.append c (front y) from funext (Fin.append_left _ _)]

/-- The Fourier rank support theorem applies to geometric polynomial twists. Freezing the extra
base coefficients preserves uniform complexity, each fibre codimension, and the top-component
refinement in the m frequencies. -/
theorem geometricTwist_support (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) (p n m b d : ℕ) :
    ∃ B p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (T : Twists k p n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b → T.finiteFibres →
    ∀ (P : Poly (Alg k) (p+n)), P.totalDegree≤d → ∀ e i : ℕ,
    let S := fun z ↦ {w | H.rank (T.geometricTwist P z w) ψ 0 i ≠ 0}
    complexity (joint (fun z ↦ {w | affineDim (T.domain z) = e ∧ w ∈ S z})) B ∧
      ∀ z, affineDim (T.domain z) = e → codimAtLeast (S z) (i-e) ∧
        (i=2*e → ∀ a : ℕ, (∀ C, topComponent (T.domain z) C e →
          a ≤ finrank (Alg k) (Submodule.span (Alg k)
            {u | ∃ x ∈ C, ∃ y ∈ C, u = T.D z x - T.D z y})) → codimAtLeast (S z) a) := by
  obtain ⟨A,size⟩ := withPhaseParameters_size p n m b d
  obtain ⟨B,p₀,bounds⟩ := fourier A
  let N := phaseCoefficientCount (p+n) d
  refine ⟨(N+(p+m))+B,p₀,?_⟩
  intro k _ _ large T ψ nt old finite P degree e i S
  let U := T.withPhaseParameters d
  let c := polynomialParameters d P
  obtain ⟨cx,est⟩ := bounds k large (N+p) n m U ψ nt (size k T old) (fun _ ↦ rfl)
    (T.withPhaseParameters_finiteFibres d finite) e i
  have dom (z) : U.domain (Fin.append c z) = T.domain z := congrArg T.domain (funext (Fin.append_right c z))
  have sets (z) : {w | H.rank U.family ψ (Fin.append (Fin.append c z) w) i≠0} = S z := by
    ext w
    change (_ ≠ 0) ↔ (_ ≠ 0)
    rw [fibre k (N+p+m) n U.family ψ _ i,T.phaseParameters_fibre P degree z w]
  refine ⟨?_,fun z dim ↦ ?_⟩
  · let strata (y : Vec (Alg k) (N+p)) :=
      {w | affineDim (U.domain y)=e ∧ H.rank U.family ψ (Fin.append y w) i≠0}
    have cut := joint_slice_complexity strata cx c
    have eq (z) : strata (Fin.append c z) = {w | affineDim (T.domain z)=e ∧ w∈S z} := by
      change {w | affineDim (U.domain (Fin.append c z))=e ∧ w∈{w | H.rank U.family ψ (Fin.append (Fin.append c z) w) i≠0}} = _
      rw [dom,sets]
    simpa only [eq] using cut
  · have use := est (Fin.append c z) ((congrArg affineDim (dom z)).trans dim)
    dsimp only at use
    rw [sets] at use
    refine ⟨use.1,fun top a span ↦ use.2 top a (fun C hc ↦ ?_)⟩
    have eq := funext (T.withPhaseParameters_outputs d c z)
    change a ≤ finrank (Alg k) (Submodule.span (Alg k)
      {u | ∃ x ∈ C, ∃ y ∈ C, u = (T.withPhaseParameters d).D (Fin.append c z) x - (T.withPhaseParameters d).D (Fin.append c z) y})
    rw [eq]
    exact span C ((dom z) ▸ hc)

end Twists
end DimensionGrowth
