/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopAffineExt
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtBinaryTop
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtProper
import Mathlib.Algebra.Module.ZMod

/-! The degree-zero side of the étale Poincaré pairing is computed on the
actual connected finite étale chart. Perfectness in the top variable gives
the full Ext result; injectivity modulo two already suffices for the
nontrivial additive-character specialization on the original phase cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Ordinary degree-zero étale cohomology with constant finite coefficients. -/
abbrev fourierConstantEtaleH0 (W : Scheme.{0}) (N : ℕ) :=
  Sheaf.H.{0} (underlyingAbelian
    ((constantSheaf W.smallEtaleTopology (ModuleCat.{0} (ZMod N))).obj (ModuleCat.of (ZMod N) (ZMod N)))) 0

/-- The dual of degree-zero cohomology on an irreducible variety is cyclic,
via evaluation on the section with constant value one. -/
def fourierConstantEtaleH0Dual (W : Scheme.{0}) [IrreducibleSpace W] (N : ℕ) :
    (fourierConstantEtaleH0 W N →+ ZMod N) ≃+ ZMod N := by
  let R := ZMod N
  let V := ModuleCat.of R R
  let F := (constantSheaf W.smallEtaleTopology (ModuleCat.{0} R)).obj V
  let η := toSheafify W.smallEtaleTopology ((Functor.const W.Etaleᵒᵖ).obj V)
  let s := η.app (op (baseObject W))
  have : IrreducibleSpace (baseObject W).left := inferInstanceAs (IrreducibleSpace W)
  have inj : Function.Injective s := Presheaf.injective_app_of_isLocallyInjective_const W.smallEtaleTopology η
    ((bot_not_cover_iff (baseObject W)).mpr inferInstance)
  let sections := (LinearEquiv.ofBijective s.hom ⟨inj,constantSection_surjective_of_irreducible V (baseObject W)⟩).toAddEquiv
  let term : IsTerminal (baseObject W) := IsTerminal.ofUniqueHom (fun A ↦ toBase A) (fun _ h ↦ eq_toBase h)
  let h0 := (Sheaf.H.equiv₀ (underlyingAbelian F) term).trans sections.symm
  exact h0.addMonoidHomCongrLeft.trans ((AddMonoidHom.toZModLinearMapEquiv N).trans
    (LinearMap.ringLmapEquivSelf R R R).toAddEquiv)

/-- The trace-pairing input is confined to integral affine finite étale
covers of principal opens of standard affine space and integral dense
models. Its target is the dual of ordinary constant cohomology on the cover. -/
def FourierFiniteEtaleAffineTrace (K : Type) [Field K] (d N : ℕ) (perfect : Prop) : Prop :=
  ∀ (W : Scheme.{0}) [IsIntegral W] [IsAffine W] (g : MvPolynomial (Fin d) K), g ≠ 0 →
    ∀ (π : W ⟶ Spec (.of (Localization.Away g))) [IsFinite π] [Etale π]
      (M : CompactificationOf (Over.mk (π ≫ Spec.algebraMap K (Localization.Away g)))),
      IsIntegral M.space → DenseRange M.immersion →
        ∃ t : fourierStacksConstantCompactExt M.immersion (ZMod N) (2*d) →+ (fourierConstantEtaleH0 W N →+ ZMod N),
          Function.Injective t ∧ (perfect → Function.Surjective t)

theorem fourierStacksExtTopDegree_of_finiteEtaleTrace {K : Type} [Field K] [IsAlgClosed K] (e : ℕ)
    (bound : FourierFiniteTypeDimensionBound K e)
    (pair : ∀ n : ℕ, FourierFiniteEtaleAffineTrace K (e+1) (2^n) True) :
    FourierStacksExtTopDegree K (e+1) := by
  apply fourierStacksExtTopDegree_of_finiteEtaleAffine e bound
  intro W _ _ g nz π fin et M integral dense n
  obtain ⟨t,inj,sur⟩ := pair n W g nz π M integral dense
  exact ⟨(AddEquiv.ofBijective t ⟨inj,sur trivial⟩).trans (fourierConstantEtaleH0Dual W _)⟩

/-- For the original Fourier specialization, a left-nondegenerate trace
pairing at modulus two suffices. No surjectivity or pairings at higher
binary precisions are needed for this bound. -/
theorem fourierStacksBinaryTopDegree_of_finiteEtaleTrace {K : Type} [Field K] [IsAlgClosed K]
    (e p : ℕ) (odd : 2 < p) (bound : FourierFiniteTypeDimensionBound K e)
    (pair : FourierFiniteEtaleAffineTrace K (e+1) 2 False) : FourierStacksBinaryTopDegree K p (e+1) := by
  intro Z f _ _ _ M integral dense
  obtain ⟨W,iW,aW,g,nz,π,fin,et,u,ou,base,du,dj,compare⟩ :=
    fourierSmoothTop_exists_finiteEtaleModel f e M dense bound
  let q := π ≫ Spec.algebraMap K (Localization.Away g)
  let L := fourierCompactification_openInterior M u q base
  obtain ⟨t,inj,_⟩ := pair W g nz π L integral dj
  let ev := fourierConstantEtaleH0Dual W 2
  let ch := (compare 2 (by decide)).some
  have emb : Function.Injective (ev ∘ t ∘ ch) := ev.injective.comp (inj.comp ch.injective)
  exact ⟨Finite.of_injective _ emb,(Nat.card_le_card_of_injective _ emb).trans_lt (by simpa using odd)⟩

end DimensionGrowth
