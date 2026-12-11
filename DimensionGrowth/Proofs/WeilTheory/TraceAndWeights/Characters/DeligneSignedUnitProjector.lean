/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCharacterOrder
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerCoverTrivialization

/-! The trivial quadratic parameter may be retained as a sign sheaf on
the additive chart. Its integral trivialization preserves the full tower. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier EtaleLinearHom BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k}
    (U : ConstructiblePhaseModel (k := k) S u)
theorem phase_eq_one_of_constant (h : ∀ x ∈ S, u x = 1) : U.phase = 1 :=
  geometricPhase_class_unique U.phase 1 U.evaluation_eq (fun x hx ↦ (map_one _).trans (h x.val hx).symm)

section Sign
attribute [local instance] Sheaf.monoidalCategory
variable {A Ω : Type} [CommRing A] [Nontrivial A] [Field Ω] [IsAlgClosed Ω] [Algebra Ω A] (two : IsUnit (2 : Ω))
    (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (one : u = 1)
    {R : Type} [CommRing R] (D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) R)
/-- On the entire additive chart, the sign of an identically one function
is the tensor unit at every precision with the given transition maps. -/
def signOneDiagramIso : D ⋙ tensorCoefficientRight (KummerSign.signSheaf u et R) ≅ D := by
  let iso := KummerSign.signSheaf_squareUnit Ω two u et R 1 (by rw [one]; simp)
  exact (KummerSign.tensorDiagram D).mapIso iso ≪≫ tensorDiagram_unit D
end Sign

variable [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    {F : Type} [Field F] {f : Spec (.of A) ⟶ Spec (.of F)} (j : TauCeti.Compactification f) (i : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => orderTraceDiagram ι ψ k r
local notation "Kχ" => ↥(characterCoefficientField ι ψ)

theorem additiveRank_eq_signedProjector_of_unit {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra Ω A]
    (two : IsUnit (2 : Ω)) (odd : ringChar k ≠ 2) (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (h : u = 1) :
    derivedOrderSystemRank ι ψ j i (D) =
      let t := orderCompactSignedCharacterRetract ι ψ k r odd j i u et
      Module.finrank (Kχ) (LinearMap.range (t.r ≫ t.i).hom) := by
  let e := signOneDiagramIso two u et h (D)
  have eq : derivedOrderSystemRank ι ψ j i (D) = derivedOrderSystemRank ι ψ j i ((D) ⋙ tensorCoefficientRight (KummerSign.signSheaf u et (O))) := by
    rw [← orderSystemRank_eq_derived,← orderSystemRank_eq_derived]
    let c := Functor.isoWhiskerRight e (fourierCompactModuleFunctor j.j (O) i)
    exact ((ModuleCat.extendScalars (orderToCharacterField ι ψ)).mapIso (lim.mapIso c)).toLinearEquiv.finrank_eq.symm
  exact eq.trans (signedDerivedOrderRank_eq_jointProjectorImage ι ψ k r odd j i u et)

end DimensionGrowth.Deligne
