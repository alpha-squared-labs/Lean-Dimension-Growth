/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightPrimitiveHypersurface
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBirationalPrincipalOpens
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField
import Mathlib.RingTheory.Localization.BaseChange

/-! Arithmetic principal opens shared by a positive-dimensional
geometrically integral affine parameter model and its hypersurface model. -/
public noncomputable section
open MvPolynomial
open scoped TensorProduct nonZeroDivisors
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 85000

variable {k : Type} [Field k] [PerfectField k]
variable (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
local notation "K" => FractionRing A
local notation "Ω" => Alg k

omit [PerfectField k] [Algebra.FiniteType k A] in
private theorem parameterFraction_geometricDomain [IsDomain (Ω ⊗[k] A)] : IsDomain ((K) ⊗[k] Ω) := by
  let inc := Algebra.TensorProduct.includeRight (R:=k) (A:=Ω) (B:=A)
  let M := A⁰.map inc
  have inj : Function.Injective inc := Algebra.TensorProduct.includeRight_injective (algebraMap k Ω).injective
  have regular : M ≤ (Ω ⊗[k] A)⁰ := map_le_nonZeroDivisors_of_injective inc.toRingHom inj le_rfl
  have : IsDomain (Localization M) := IsLocalization.isDomain_of_le_nonZeroDivisors _ regular
  let e := IsLocalization.tensorProductEquivOfMapIncludeRight k Ω A⁰ (K) (Localization M)
  let σ := (Algebra.TensorProduct.comm k (K) Ω).toRingEquiv.trans e.toRingEquiv
  exact MulEquiv.isDomain (Localization M) σ.toMulEquiv

private theorem parameterHypersurface_dimension {k : Type} [Field k] {u : ℕ} (P : Poly k (u+2))
    (nz : P ≠ 0) (nu : ¬ IsUnit P) : ringKrullDim (Poly k (u+2) ⧸ Ideal.span {P}) = (u+1:ℕ) := by
  have sum := affineHypersurface_dimension P nz nu
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at sum
  cases h : ringKrullDim (Poly k (u+2) ⧸ Ideal.span {P}) with
  | bot =>
    rw [h] at sum
    exact (WithBot.bot_ne_coe (a:=((u+2:ℕ):ℕ∞)) sum).elim
  | coe e =>
    rw [h] at sum
    cases e with
    | top =>
      have imp : (⊤ : ℕ∞) + 1 = (u+2:ℕ) := WithBot.coe_injective sum
      rw [top_add] at imp
      exact (ENat.top_ne_natCast _ imp).elim
    | coe n =>
      have eq : ((n+1:ℕ):ℕ∞) = (u+2:ℕ) := WithBot.coe_injective sum
      have sz : n+1 = u+2 := by exact_mod_cast eq
      exact_mod_cast (show n = u+1 by omega)

private def parameterAway_congr {S T : Type} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (e : S ≃ₐ[k] T) (g : T) : Localization.Away (e.symm g) ≃ₐ[k] Localization.Away g :=
  IsLocalization.algEquivOfAlgEquiv (M:=Submonoid.powers (e.symm g)) (T:=Submonoid.powers g) _ _ e
    (by rw [Submonoid.map_powers,e.apply_symm_apply])

/-- An arbitrary geometrically integral affine variety over a perfect field
of positive dimension admits an absolutely irreducible hypersurface of the
same dimension with isomorphic nonempty principal opens over that field. -/
theorem affineParameter_hypersurfaceModel [IsDomain (Ω ⊗[k] A)] (d : ℕ) (dim : ringKrullDim A = (d+1:ℕ)) :
    ∃ P : Poly k (d+2), Irreducible (geometric P) ∧
      ringKrullDim (Poly k (d+2) ⧸ Ideal.span {P}) = (d+1:ℕ) ∧ ∃ (g : A) (h : Poly k (d+2) ⧸ Ideal.span {P}), g ≠ 0 ∧ h ≠ 0 ∧
        Nonempty (Localization.Away g ≃ₐ[k] Localization.Away h) := by
  have geom := parameterFraction_geometricDomain (k:=k) A
  have dA := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} k A (K)).1
  have tr : ∃ a : K, Transcendental k a := by
    by_contra! alg
    have algK : Algebra.IsAlgebraic k (K) := ⟨fun x ↦ Classical.not_not.mp (alg x)⟩
    have zero := trdeg_eq_zero_iff.mpr algK
    rw [zero,dim] at dA
    have eq : ((d+1:ℕ) : WithBot ℕ∞) = 0 := by simpa using dA
    have imp : d+1 = 0 := by exact_mod_cast eq
    omega
  obtain ⟨a,ta⟩ := tr
  obtain ⟨u,P,v,irr,ker,gen⟩ := parameterFunctionField_hypersurface ta
  let ι := IsScalarTower.toAlgHom k A (K)
  let b := MvPolynomial.aeval (R:=k) v
  let eA := AlgEquiv.ofInjective ι (IsFractionRing.injective A (K))
  let eQ : (Poly k (u+2) ⧸ Ideal.span {P}) ≃ₐ[k] b.range := (Ideal.quotientEquivAlgOfEq k ker.symm).trans (Ideal.quotientKerEquivRange b)
  have : IsFractionRing ι.range (K) := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨r,s,_,eq⟩ := IsFractionRing.div_surjective A z
    exact ⟨eA r,eA s,eq.symm⟩
  have : IsFractionRing b.range (K) := IsFractionRing.of_field _ _ fun z ↦ by
    have mem : z ∈ IntermediateField.adjoin k (Set.range v) := gen ▸ IntermediateField.mem_top
    obtain ⟨r,hr,s,hs,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp mem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    exact ⟨⟨_,hr⟩,⟨_,hs⟩,eq⟩
  have fA : ι.range.FG := by simpa only [Algebra.map_top] using (Subalgebra.FG.map ι (Algebra.FiniteType.out (R:=k) (A:=A)))
  have fQ : b.range.FG := by simpa only [Algebra.map_top] using (Subalgebra.FG.map b (Algebra.FiniteType.out (R:=k) (A:=Poly k (u+2))))
  have := b.range.fg_iff_finiteType.mp fQ
  have dQ := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} k b.range (K)).1
  have nP : P ≠ 0 := fun z ↦ irr.ne_zero (by rw [z]; exact map_zero _)
  have uP : ¬ IsUnit P := fun unit ↦ irr.not_isUnit (unit.map (map (algebraMap k Ω)))
  have dimQ := parameterHypersurface_dimension P nP uP
  have sameDim := (ringKrullDim_eq_of_ringEquiv eQ.toRingEquiv).trans (dQ.trans dA.symm)
  rw [dimQ,dim] at sameDim
  obtain rfl : u = d := by exact_mod_cast (Nat.add_right_cancel (by exact_mod_cast sameDim) : u=d)
  obtain ⟨g,h,ng,nh,⟨iso⟩⟩ := parameterModels_commonPrincipalOpen ι.range b.range fA fQ
  exact ⟨P,irr,dimQ,eA.symm g,eQ.symm h,fun z ↦ ng (eA.symm.injective (z.trans eA.symm.map_zero.symm)),
    fun z ↦ nh (eQ.symm.injective (z.trans eQ.symm.map_zero.symm)),
    ⟨(parameterAway_congr eA g).trans (iso.trans (parameterAway_congr eQ h).symm)⟩⟩

end DimensionGrowth
