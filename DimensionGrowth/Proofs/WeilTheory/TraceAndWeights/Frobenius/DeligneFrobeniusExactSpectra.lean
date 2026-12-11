/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseDeckRealization
public import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! Multiplicities in an equivariant long exact sequence. Connecting maps
contribute their image spectra in two adjacent degrees, even for nonsemisimple
Frobenius operators. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne

/-- A cohomology space with its arithmetic Frobenius. -/
structure FrobeniusModule where
  space : ModuleCat.{0} ℂ
  finite : Module.Finite ℂ space
  frobenius : Module.End ℂ space

attribute [instance] FrobeniusModule.finite

namespace FrobeniusModule

def spectrum (V : FrobeniusModule) : Multiset ℂ := V.frobenius.charpoly.roots

/-- An equivariant linear map induces Frobenius on its kernel and image. -/
structure Map (U V : FrobeniusModule) where
  hom : U.space →ₗ[ℂ] V.space
  commute : ∀ x, hom (U.frobenius x) = V.frobenius (hom x)

namespace Map
variable {U V W : FrobeniusModule} (f : Map U V)

theorem ker_stable : ∀ x ∈ f.hom.ker, U.frobenius x ∈ f.hom.ker := by
  intro x hx
  exact (f.commute x).trans ((congrArg V.frobenius (LinearMap.mem_ker.mp hx)).trans V.frobenius.map_zero)

theorem range_stable : ∀ y ∈ f.hom.range, V.frobenius y ∈ f.hom.range := by
  rintro y ⟨x,rfl⟩
  exact ⟨U.frobenius x,f.commute x⟩

def kernelSpectrum : Multiset ℂ := (U.frobenius.restrict f.ker_stable).charpoly.roots
def imageSpectrum : Multiset ℂ := (V.frobenius.restrict f.range_stable).charpoly.roots

/-- The first isomorphism theorem intertwines Frobenius on the quotient by
the kernel and the image, with the whole characteristic polynomial. -/
theorem spectrum_eq_kernel_add_image : U.spectrum = f.kernelSpectrum + f.imageSpectrum := by
  let N := f.hom.ker
  let T := N.mapQ N U.frobenius f.ker_stable
  let R := V.frobenius.restrict f.range_stable
  let e := f.hom.quotKerEquivRange
  have comm (x : U.space ⧸ N) : e (T x) = R (e x) := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact Subtype.ext (f.commute x)
  have conj : e.conj T = R := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
    exact comm x
  have polynomial : T.charpoly = R.charpoly := (e.charpoly_conj T).symm.trans (congrArg LinearMap.charpoly conj)
  rw [spectrum,LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ N U.frobenius f.ker_stable,
    Polynomial.roots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero)]
  exact congrArg (f.kernelSpectrum + ·) (congrArg Polynomial.roots polynomial)

theorem imageSpectrum_eq_kernelSpectrum (g : Map V W) (exactAt : f.hom.range = g.hom.ker) :
    f.imageSpectrum = g.kernelSpectrum := by
  let e := LinearEquiv.ofEq _ _ exactAt
  have conj : e.conj (V.frobenius.restrict f.range_stable) = V.frobenius.restrict g.ker_stable := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
    apply Subtype.ext
    rfl
  exact congrArg Polynomial.roots ((e.charpoly_conj _).symm.trans (congrArg LinearMap.charpoly conj))

/-- The entire middle spectrum is accounted for by the two images of an
equivariant exact pair. -/
theorem spectrum_of_exact (g : Map V W) (exactAt : f.hom.range = g.hom.ker) :
    V.spectrum = f.imageSpectrum + g.imageSpectrum :=
  g.spectrum_eq_kernel_add_image.trans (congrArg (· + g.imageSpectrum) (f.imageSpectrum_eq_kernelSpectrum g exactAt).symm)

end Map

/-- Five consecutive terms of a Frobenius-equivariant long exact sequence.
The kernel and cokernel corrections are the Frobenius spectra of the images
of the incoming and outgoing connecting morphisms. -/
theorem localization_spectra {Cprev A B C Anext : FrobeniusModule}
    (δprev : Map Cprev A) (f : Map A B) (g : Map B C) (δ : Map C Anext)
    (hA : δprev.hom.range = f.hom.ker) (hB : f.hom.range = g.hom.ker)
    (hC : g.hom.range = δ.hom.ker) :
    A.spectrum + C.spectrum = B.spectrum + δprev.imageSpectrum + δ.imageSpectrum := by
  rw [δprev.spectrum_of_exact f hA,f.spectrum_of_exact g hB,g.spectrum_of_exact δ hC]
  ac_rfl

end FrobeniusModule
end DimensionGrowth.Deligne
