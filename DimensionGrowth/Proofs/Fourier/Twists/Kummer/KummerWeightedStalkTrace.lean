/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerWeightedFrobenius
public import Mathlib.LinearAlgebra.Trace

/-! The local trace function of the weighted phase on the original
finite extension, computed on the stalk of the tensor sheaf. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth.KummerSign
attribute [local instance] Sheaf.monoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A Ω R : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [CommRing R]
  (r u : A) (et : Algebra.Etale A (ArtinSchreierTwist.Cover k r)) (eu : Algebra.Etale A (Cover u))
  (ψ : AddChar k R)
local notation "F" => ArtinSchreierTwist.characterSheaf r et ψ
local notation "G" => signSheaf u eu R

/-- The stalk of the tensor sheaf itself is a free line, over the
original coefficient ring. -/
def weightedStalkLine (f : A →+* Ω) (base : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a)
    (hu : IsUnit u) (two : IsUnit (2:A)) :
    (((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))).sheafFiber (A := ModuleCat.{0} R)).obj ((F) ⊗ (G))) ≃ₗ[R] R := by
  let Φ := Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom f))
  let z := (ArtinSchreierTwist.exists_root k Ω (f r)).choose
  let x : ArtinSchreierTwist.Fibre k (f r) := ⟨z,(ArtinSchreierTwist.exists_root k Ω (f r)).choose_spec⟩
  let a := ArtinSchreierTwist.characterStalkEvaluation r et ψ f base x
  let b := stalkLine u eu f R hu two
  exact (Functor.Monoidal.μIso (Φ.sheafFiber (A := ModuleCat.{0} R)) (F) (G)).symm.toLinearEquiv.trans
    ((TensorProduct.congr a b).trans (TensorProduct.lid R R))

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra k K] [Algebra K Ω]
  [IsScalarTower k K Ω] [Algebra.IsAlgebraic K Ω]

/-- The actual linear trace at an extension-field point is the
quadratically weighted additive character on its residue field. -/
theorem weightedStalk_frobeniusTrace [Nontrivial R] (f : A →ₐ[k] K) (hu : IsUnit u) (odd : ringChar K ≠ 2) :
    let Φ := AffineEtaleStalk.geometricPoint (Ω := Ω) f.toRingHom
    let g := AffineEtaleStalk.pointMap f.toRingHom (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹
    LinearMap.trace R ((Φ.sheafFiber (A := ModuleCat.{0} R)).obj ((F) ⊗ (G))) (g.sheafFiber.app ((F) ⊗ (G))).hom =
      ψ (Algebra.trace k K (f r)) * (quadraticChar K (f u) : R) := by
  dsimp only
  have nz : (2:k) ≠ 0 := fun h ↦ Ring.two_ne_zero odd (by simpa only [map_ofNat,map_zero] using congrArg (algebraMap k K) h)
  have two : IsUnit (2:A) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr nz).map (algebraMap k A)
  let e := weightedStalkLine r u et eu ψ ((algebraMap K Ω).comp f.toRingHom)
    (ArtinSchreierTwist.geometricBase_compatible f.toRingHom f.commutes) hu two
  let : Module.Free R _ := Module.Free.of_equiv e.symm
  let : Module.Finite R _ := Module.Finite.equiv e.symm
  rw [weightedStalk_geometricFrobenius r u et eu ψ f hu odd]
  rw [ModuleCat.hom_smul,ModuleCat.hom_id,map_smul,LinearMap.trace_id,e.finrank_eq,Module.finrank_self]
  simp

end DimensionGrowth.KummerSign
