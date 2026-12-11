/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishing
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseCoverCompactification
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange

/-! Compact cohomology of the additive trace sheaf on any compactification
of an affine phase. The vanishing input is constant coefficients on the
underlying finite étale Artin–Schreier cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Algebra L A] [Nontrivial A]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra L Ω] [Algebra Ω A] [Algebra.FiniteType Ω A]
    (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "T" => orderTraceDiagram ι ψ L r
local notation "f" => Spec.algebraMap Ω A
local notation "π" => Spec.algebraMap A (Cover L r)

/-- Each individual level vanishes on the specified compactification as
soon as constant binary compact cohomology vanishes on the covering scheme. -/
theorem orderTraceLevel_of_binaryModels (C : TauCeti.Compactification (f)) (q : ℕ) (odd : ringChar L ≠ 2)
    (binary : ∀ J : TauCeti.Compactification ((π) ≫ (f)), Subsingleton (fourierStacksConstantCompactExt J.j (ZMod 2) q))
    (a : ℕᵒᵖ) : IsZero ((fourierCompactModuleFunctor C.j (O) q).obj ((T).obj a)) := by
  obtain ⟨M,W,i,g,oi,fg,sq⟩ := fourierPhase_finiteCoverCompactification (k:=L) (K:=Ω) r
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Ω A
  have : Module.Finite A (Cover L r) := Module.Finite.of_basis (finiteEtale_fibre L A r).2.some
  have : IsNoetherianRing (Cover L r) := Algebra.FiniteType.isNoetherianRing A (Cover L r)
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  let J : TauCeti.Compactification ((π) ≫ (f)) := TauCeti.Compactification.ofHom i (g ≫ M.p)
    (by rw [← Category.assoc,←sq.w,Category.assoc,M.obj.ι_π])
  let cmp := (EndpointOrthogonality.compactModels_of_baseChange C M (T) (fun c ↦
    ⟨2^c.unop,pow_pos (by decide) _,orderTraceDiagram_exponent ι ψ L r c.unop⟩)
    (fun h _ ↦ Marmon.proper_torsionBaseChange h) (fun h _ ↦ Marmon.proper_torsionBaseChange h) q).some
  apply IsZero.of_iso _ (cmp.app a)
  obtain ⟨n,rfl⟩ := Opposite.op_surjective a
  cases n with
  | zero =>
    have h := orderTraceDiagram_exponent ι ψ L r 0
    have z : IsZero ((T).obj (op 0)) := (IsZero.iff_id_eq_zero _).mpr (by simpa using h)
    exact (fourierCompactModuleFunctor M.j (O) q).map_isZero z
  | succ n =>
    exact @ModuleCat.isZero_of_subsingleton _ _ _ (orderTraceCompact_of_coverBinary ι ψ L r M.j i g sq odd q n (binary J))

end DimensionGrowth.BettiPhaseGraph
