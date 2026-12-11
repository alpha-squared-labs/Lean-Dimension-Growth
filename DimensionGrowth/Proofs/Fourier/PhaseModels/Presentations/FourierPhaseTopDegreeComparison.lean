/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseCoverShapiro
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksCoverCohomology

/-! Reduction of the actual leading character group on a geometric Fourier
chart to the constant top group of its smooth irreducible additive cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

/-- The underlying abelian groups in the Stacks smooth, irreducible top-degree
theorem. The single hypothesis concerns constant coefficients on proper models. -/
def FourierStacksTopDegree (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ (Z : Scheme.{0}) (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension e p]
    [TopologicalSpace.NoetherianSpace Z] [IrreducibleSpace Z] (M : TauCeti.Compactification p) (n : ℕ),
    Nonempty (fourierStacksConstantCompact M.j (ZMod (2^n)) (2*e) ≃+ ZMod (2^n))

/-- With the geometric top-degree input, all specializations of the actual
regular coefficient system in degree twice the dimension vanish on one model
of the base. The comparison works with the extension by zero in Stacks. -/
theorem fourierPhase_topDegree_of_stacks {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] [Algebra k K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra k A] (r : A) (e : ℕ) (odd : ringChar k ≠ 2) (degree : FourierStacksTopDegree K e)
    [IsDomain (Cover k r)] [SmoothOfRelativeDimension e (Spec.algebraMap A (Cover k r) ≫ Spec.algebraMap K A)] :
    ∃ M : TauCeti.Compactification (Spec.algebraMap K A), ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
      IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (topTwistAdicDiagram (k := k) r M.j (2*e)))) := by
  obtain ⟨M,W,i,g,oi,finite,square⟩ := fourierPhase_finiteCoverCompactification (k := k) (K := K) r
  let V := Spec (.of (Cover k r))
  let p := Spec.algebraMap A (Cover k r) ≫ Spec.algebraMap K A
  have : Smooth p := SmoothOfRelativeDimension.smooth e p
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  have : IsNoetherianRing (Cover k r) := Algebra.FiniteType.isNoetherianRing A (Cover k r)
  have : TopologicalSpace.NoetherianSpace V := inferInstanceAs (TopologicalSpace.NoetherianSpace (Spec (.of (Cover k r))))
  let L := TauCeti.Compactification.ofHom i (g ≫ M.p) (by rw [← Category.assoc,← square.w,Category.assoc,M.obj.ι_π])
  refine ⟨M,fun ι ψ nt ↦ fourierPhase_specialize_of_coverDegree r M.j i g square (2*e) (fun n ↦ ?_) odd ι ψ nt⟩
  exact ⟨(fourierStacksConstantCompactEquiv i (ZMod (2^n)) (2*e)).trans (degree V p L n).some⟩

end DimensionGrowth
