/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtBinarySpecialization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtIntegralModel

/-! Mod-two compact top-degree groups on integral dense models suffice
for the geometric leading Fourier specialization. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

/-- A bound on a single constant-coefficient Ext group on integral proper
models of smooth irreducible charts of the specified dimension. -/
def FourierStacksBinaryTopDegree (K : Type) [Field K] (p e : ℕ) : Prop :=
  ∀ (Z : Scheme.{0}) (g : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension e g]
    [TopologicalSpace.NoetherianSpace Z] [IrreducibleSpace Z] (M : CompactificationOf (Over.mk g)),
    IsIntegral M.space → DenseRange M.immersion →
    Finite (fourierStacksConstantCompactExt M.immersion (ZMod 2) (2*e)) ∧
      Nat.card (fourierStacksConstantCompactExt M.immersion (ZMod 2) (2*e)) < p

/-- The smooth irreducible Stacks theorem supplies the bound at every
odd characteristic, by its single coefficient case N = 2. -/
theorem fourierStacksBinaryTopDegree_of_ext {K : Type} [Field K] {e p : ℕ} (odd : 2 < p)
    (degree : FourierStacksExtTopDegree K e) : FourierStacksBinaryTopDegree K p e := by
  intro Z g _ _ _ M _ _
  let v : fourierStacksConstantCompactExt M.immersion (ZMod 2) (2*e) ≃+ ZMod 2 := (degree Z g M 1).some
  exact ⟨Finite.of_injective v v.injective,(Nat.card_congr v.toEquiv).trans_lt (by simpa using odd)⟩

/-- On a geometric phase chart with smooth irreducible full additive cover,
a mod-two size bound on integral dense models implies leading character
vanishing. The returned compactification is independent of the character. -/
theorem fourierPhase_topDegree_of_binaryStacks {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] [Algebra k K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra k A] (r : A) (e : ℕ) (odd : ringChar k ≠ 2)
    (degree : FourierStacksBinaryTopDegree K (ringChar k) e) [IsDomain (Cover k r)]
    [SmoothOfRelativeDimension e (Spec.algebraMap A (Cover k r) ≫ Spec.algebraMap K A)] :
    ∃ M : TauCeti.Compactification (Spec.algebraMap K A), ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
      IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (topTwistAdicDiagram (k := k) r M.j (2*e)))) := by
  obtain ⟨M,W,i,g,oi,finite,square⟩ := fourierPhase_finiteCoverCompactification (k := k) (K := K) r
  let V := Spec (.of (Cover k r))
  let p := Spec.algebraMap A (Cover k r) ≫ Spec.algebraMap K A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  have : IsNoetherianRing (Cover k r) := Algebra.FiniteType.isNoetherianRing A (Cover k r)
  have : TopologicalSpace.NoetherianSpace V := inferInstanceAs (TopologicalSpace.NoetherianSpace (Spec (.of (Cover k r))))
  have : IsIntegral V := inferInstanceAs (IsIntegral (Spec (.of (Cover k r))))
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  let f : Over.mk p ⟶ Over.mk (i.imageι ≫ g ≫ M.p) := Over.homMk i.toImage (by
    change i.toImage ≫ i.imageι ≫ g ≫ M.p = p
    rw [← Category.assoc,Scheme.Hom.toImage_imageι,← Category.assoc,← square.w,Category.assoc,M.obj.ι_π])
  let L : CompactificationOf (Over.mk p) := ⟨StructuredArrow.mk f,inferInstanceAs (IsOpenImmersion i.toImage),
    inferInstanceAs (IsProper (i.imageι ≫ g ≫ M.p))⟩
  obtain ⟨fin,small⟩ := degree V p L (inferInstanceAs (IsIntegral i.image)) i.toImage.denseRange
  let : Finite (fourierStacksConstantCompactExt i.toImage (ZMod 2) (2*e)) := fin
  let v := fourierStacksExtSchematicClosure i (ZMod 2) (2*e)
  refine ⟨M,fun ι ψ nt ↦ fourierPhase_specialize_of_binaryExt r M.j i g square (2*e)
    (Finite.of_injective v v.injective) ((Nat.card_congr v.toEquiv).trans_lt small) odd ι ψ nt⟩

end DimensionGrowth
