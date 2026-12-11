/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Ideal.Height
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.Derivation.Localization

/-! At a prime of ambient height at most two, a nonzero partial
derivative makes the local hypersurface ring integrally closed.
The cotangent space of the ambient regular local ring has dimension
at most two, and the hypersurface equation represents a nonzero vector. -/

public noncomputable section
open Module MvPolynomial IsLocalRing
namespace DimensionGrowth

private theorem cotangent_twoGenerators {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (cap : finrank (ResidueField B) (CotangentSpace B)≤2) (f : maximalIdeal B)
    (regular : (f:B)∉maximalIdeal B^2) :
    ∃ g : B, Ideal.span {(f:B),g}=maximalIdeal B := by
  classical
  let K := ResidueField B
  let t := toCotangentSpace B f
  have nz : t≠0 := fun z ↦ regular (((maximalIdeal B).toCotangent_eq_zero f).mp z)
  have pair : ∃ w : CotangentSpace B, Submodule.span K {w,t}=⊤ := by
    by_cases full : K ∙ t=⊤
    · exact ⟨t,by simpa using full⟩
    obtain ⟨w,_,out⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr full)
    have ind : LinearIndependent K ![w,t] := linearIndependent_fin2.mpr
      ⟨nz,fun a eq ↦ out (Submodule.mem_span_singleton.mpr ⟨a,eq⟩)⟩
    have span := ind.span_eq_top_of_card_eq_finrank' (le_antisymm ind.fintype_card_le_finrank
      (by simpa only [Fintype.card_fin] using cap))
    exact ⟨w,by simpa only [Matrix.range_cons_cons_empty] using span⟩
  obtain ⟨w,span⟩ := pair
  obtain ⟨g,hg⟩ := (maximalIdeal B).toCotangent_surjective w
  have gens : Submodule.span B ({g,f} : Set (maximalIdeal B))=⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    rw [Set.image_insert_eq,Set.image_singleton]
    change Submodule.span K {(maximalIdeal B).toCotangent g,t}=⊤
    exact hg ▸ span
  have lifted := congrArg (Submodule.map (maximalIdeal B).subtype) gens
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,Set.image_insert_eq,Set.image_singleton] at lifted
  change Ideal.span {(g:B),(f:B)}=maximalIdeal B at lifted
  exact ⟨g,by rw [Set.pair_comm]; exact lifted⟩

private theorem normalQuotient_of_cotangentParameter {B A : Type} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    (φ : B →+* A) (onto : Function.Surjective φ) (cap : finrank (ResidueField B) (CotangentSpace B)≤2)
    (f : B) (mem : f∈maximalIdeal B) (reg : f∉maximalIdeal B^2) (zero : φ f=0) :
    IsIntegrallyClosed A := by
  obtain ⟨g,gens⟩ := cotangent_twoGenerators cap ⟨f,mem⟩ reg
  have mapped := congrArg (Ideal.map φ) gens
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,zero,Ideal.span_insert,Ideal.span_singleton_zero,bot_sup_eq,
    map_maximalIdeal_of_surjective φ onto] at mapped
  have principal : (maximalIdeal A).IsPrincipal := ⟨φ g,mapped.symm⟩
  let _ : IsPrincipalIdealRing A :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 5 1).mp principal
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A height-one local ring of an integral hypersurface is normal if
some ambient partial derivative is nonzero in its residue field. -/
theorem hypersurface_heightTwo_localNormal {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (irr : Irreducible F) (p : Ideal (Poly k n ⧸ Ideal.span {F})) [p.IsPrime]
    (height : Ideal.height (p.comap (Ideal.Quotient.mk (Ideal.span {F})))≤2)
    {j : Fin n} (smooth : pderiv j F∉p.comap (Ideal.Quotient.mk _)) :
    IsIntegrallyClosed (Localization.AtPrime p) := by
  let I := Ideal.span {F}
  let _ : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  let q := Ideal.Quotient.mk I
  let P := p.comap q
  let B := Localization.AtPrime P
  let A := Localization.AtPrime p
  let φ := Localization.localRingHom P p q rfl
  have onto : Function.Surjective φ := RingHom.surjective_localRingHom_of_surjective q Ideal.Quotient.mk_surjective p
  let f := algebraMap (Poly k n) B F
  have mem : f∈maximalIdeal B := (IsLocalization.AtPrime.to_map_mem_maximal_iff B P F).mpr
    (show q F∈p from (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)) ▸ p.zero_mem)
  have cap : finrank (ResidueField B) (CotangentSpace B)≤2 := by
    have eq := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp (inferInstance : IsRegularLocalRing B)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P B] at eq
    exact_mod_cast eq.trans_le (WithBot.coe_le_coe.mpr height)
  have zero : φ f=0 := by
    rw [Localization.localRingHom_to_map]
    simp only [q,I,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F),map_zero]
  exact normalQuotient_of_cotangentParameter (B:=B) (A:=A) φ onto cap f mem
    ((pderiv j).algebraMap_notMem_maximalIdeal_sq smooth) zero

end DimensionGrowth
