/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.AdjoinRoot

/-! Irreducibility of plane equations after a polynomial change of the
second coordinate of degree coprime to the degree in the first. -/

@[expose] public noncomputable section
open Polynomial IntermediateField
open scoped Classical Polynomial
namespace DimensionGrowth

theorem polynomial_irreducible_coprime_extension {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} (irr : Irreducible f)
    (cop : f.natDegree.Coprime (Module.finrank K L)) :
    Irreducible (f.map (algebraMap K L)) := by
  let F := f.map (algebraMap K L)
  have deg : F.natDegree = f.natDegree := natDegree_map _
  have nz : F ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 irr.ne_zero
  have pos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible irr)
  have nu : ¬ IsUnit F := fun h ↦ by
    exact (natDegree_pos_iff_degree_pos.mp (deg.symm ▸ pos)).ne' (degree_eq_zero_of_isUnit h)
  obtain ⟨g, gi, dv⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
  let : Fact (Irreducible g) := ⟨gi⟩
  let x := AdjoinRoot.root g
  have root : aeval x f = 0 := by
    rw [← aeval_map_algebraMap L]
    exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ dv (AdjoinRoot.eval₂_root g)
  have mn := minpoly.Irreducible.eq_minpoly irr root
  have nd : f.natDegree = (minpoly K x).natDegree := by
    conv_lhs => rw [mn, natDegree_C_mul (leadingCoeff_ne_zero.mpr irr.ne_zero)]
  have int : IsIntegral K x := minpoly.ne_zero_iff.mp (fun h ↦ irr.ne_zero (by simpa [h] using mn))
  have dvd := minpoly.degree_dvd int
  rw [←nd, ← Module.finrank_mul_finrank K L (AdjoinRoot g),
    (AdjoinRoot.powerBasis gi.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at dvd
  have size := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible gi))
    (cop.dvd_of_dvd_mul_left dvd)
  exact (associated_of_dvd_of_natDegree_le dv nz (deg.trans_le size)).irreducible gi

theorem planePolynomial_irreducible_comp {K : Type*} [Field K] {f : K[X][X]}
    (irr : Irreducible f) (pos : 0 < f.natDegree) (g : K[X]) (nonconstant : 0 < g.natDegree)
    (cop : f.natDegree.Coprime g.natDegree) :
    Irreducible (f.map (aeval g).toRingHom) := by
  let ι := algebraMap K[X] (RatFunc K)
  let r := ι g
  have hr : Transcendental K r := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨c, hc⟩
    have eq := congrArg RatFunc.num hc
    change (ι g).num = (RatFunc.C c).num at eq
    simp [ι] at eq
    simp [eq] at nonconstant
  let e := RatFunc.algEquivOfTranscendental r hr
  have rank : Module.finrank K⟮r⟯ (RatFunc K) = g.natDegree := by
    rw [RatFunc.finrank_eq_max_natDegree]
    simp [r, ι]
  have primitive := irr.isPrimitive pos.ne'
  have frac : Irreducible (f.map ι) :=
    (primitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp irr
  let E := Polynomial.mapEquiv e.toRingEquiv
  have he : Irreducible (E (f.map ι)) := (MulEquiv.irreducible_iff (f := E)).mpr frac
  have hc : (E (f.map ι)).natDegree.Coprime (Module.finrank K⟮r⟯ (RatFunc K)) := by
    change ((f.map ι).map e.toRingHom).natDegree.Coprime _
    simpa only [rank, ι, natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective K[X] (RatFunc K))] using cop
  have hi := polynomial_irreducible_coprime_extension he hc
  let φ : K[X] →+* K[X] := (aeval g).toRingHom
  have prim : (f.map φ).IsPrimitive := by
    rw [isPrimitive_iff_contentIdeal_eq_top, contentIdeal_map_eq_map_contentIdeal,
      (isPrimitive_iff_contentIdeal_eq_top f).mp primitive, Ideal.map_top]
  apply (prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mpr
  change Irreducible (((f.map ι).map e.toRingHom).map (algebraMap K⟮r⟯ (RatFunc K))) at hi
  simp only [Polynomial.map_map] at hi ⊢
  convert hi using 2
  ext a
  · simp [ι, φ]
    exact (congrArg Subtype.val (e.commutes a)).symm
  · simp [ι, φ, e, r]

end DimensionGrowth
