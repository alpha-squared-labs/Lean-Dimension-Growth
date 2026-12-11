/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveCount
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Frobenius descent for the projective points counted by Marmon.
Fixing a projective line need only fix the ratios of its coordinates.
The coordinate normalization works in every characteristic. -/

@[expose] public noncomputable section
open MvPolynomial Projectivization
namespace DimensionGrowth.Marmon
variable {k L : Type} [Field k] [Field L] {n r : ℕ}
set_option quotPrecheck false

def coordinateMap (σ : k →+* L) : Vec k n →ₛₗ[σ] Vec L n where
  toFun := extendVec σ
  map_add' x y := funext fun i ↦ σ.map_add (x i) (y i)
  map_smul' c x := funext fun i ↦ σ.map_mul c (x i)

theorem coordinateMap_injective (σ : k →+* L) : Function.Injective (coordinateMap (n := n) σ) :=
  fun _ _ h ↦ funext fun i ↦ σ.injective (congrFun h i)

def mapProjectiveCoordinates (σ : k →+* L) : Point k n → Point L n :=
  Projectivization.map (coordinateMap σ) (coordinateMap_injective σ)

theorem mapProjectiveCoordinates_injective (σ : k →+* L) :
    Function.Injective (mapProjectiveCoordinates (n := n) σ) := by
  intro x y h
  have e := show mapProjectiveCoordinates σ (mk k x.rep x.rep_ne_zero) =
      mapProjectiveCoordinates σ (mk k y.rep y.rep_ne_zero) by simpa using h
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' L ..).mp e
  have row (i) : c * σ (y.rep i) = σ (x.rep i) := congrFun hc i
  obtain ⟨j,hj⟩ : ∃ j, y.rep j ≠ 0 := Function.ne_iff.mp y.rep_ne_zero
  let a := x.rep j / y.rep j
  have scale : σ a = c := by
    rw [show σ a = σ (x.rep j) / σ (y.rep j) from map_div₀ ..]
    exact (div_eq_iff ((map_ne_zero σ).mpr hj)).mpr (row j).symm
  rw [←x.mk_rep,←y.mk_rep]
  refine (mk_eq_mk_iff' k ..).mpr ⟨a,funext fun i ↦ σ.injective ?_⟩
  change σ (a * y.rep i) = _
  rw [map_mul,scale,row]

theorem mapProjectiveCoordinates_mem {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (σ : k →+* L) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (x : Point k n) :
    mapProjectiveCoordinates σ x ∈ projectiveLocus (fun i ↦ MvPolynomial.map σ (fs i)) ↔ x ∈ projectiveLocus fs := by
  conv_lhs => rw [← x.mk_rep]
  change mk L (coordinateMap σ x.rep) _ ∈ projectiveLocus (fun i ↦ MvPolynomial.map σ (fs i)) ↔ _
  rw [projectiveLocus_mk_iff (fun i ↦ (hom i).map σ)]
  change (∀ i, eval (extendVec σ x.rep) (MvPolynomial.map σ (fs i)) = 0) ↔ ∀ i, eval x.rep (fs i) = 0
  have ev i : eval (extendVec σ x.rep) (MvPolynomial.map σ (fs i)) = σ (eval x.rep (fs i)) :=
    (MvPolynomial.map_eval σ x.rep (fs i)).symm
  simp only [ev,map_eq_zero]

variable [Fintype k] [Algebra k L]
local notation "Frob" => (FiniteField.frobeniusAlgHom k L).toRingHom

/-- A geometric projective point is Frobenius-fixed precisely when
its coordinates can be chosen over the original finite field. -/
theorem projectiveFrobenius_fixed_iff (x : Point L n) :
    mapProjectiveCoordinates (Frob) x = x ↔ x ∈ Set.range (mapProjectiveCoordinates (algebraMap k L)) := by
  constructor
  · intro hx
    obtain ⟨j,hj⟩ : ∃ j, x.rep j ≠ 0 := Function.ne_iff.mp x.rep_ne_zero
    let w := (x.rep j)⁻¹ • x.rep
    have wj : w j = 1 := inv_mul_cancel₀ hj
    have nw : w ≠ 0 := fun h ↦ one_ne_zero (wj.symm.trans (congrFun h j))
    have point : mk L w nw = x :=
      ((mk_eq_mk_iff' L ..).mpr ⟨(x.rep j)⁻¹,rfl⟩).trans x.mk_rep
    rw [← point] at hx
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff' L ..).mp hx
    have row i : c * w i = (Frob) (w i) := congrFun hc i
    have unit := row j
    rw [wj,map_one,mul_one] at unit
    have lifts (i) : ∃ v : k, algebraMap k L v = w i := by
      apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (w i)).mp
      simpa only [unit,one_mul,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        FiniteField.frobeniusAlgHom_apply,Nat.card_eq_fintype_card] using (row i).symm
    choose v hv using lifts
    have vector : coordinateMap (algebraMap k L) v = w := funext hv
    have nonzero : v ≠ 0 := fun h ↦ nw (by rw [←vector,h,map_zero])
    refine ⟨mk k v nonzero,Eq.trans ?_ point⟩
    change mk L (coordinateMap (algebraMap k L) v) _ = mk L w nw
    congr 1
  · rintro ⟨p,rfl⟩
    rw [← p.mk_rep]
    change mk L (coordinateMap (Frob) (coordinateMap (algebraMap k L) p.rep)) _ =
      mk L (coordinateMap (algebraMap k L) p.rep) _
    congr 1
    exact funext fun i ↦ (FiniteField.frobeniusAlgHom k L).commutes (p.rep i)

def fixedProjectiveLocus (fs : Fin r → Poly k n) : Set (Point L n) :=
  {x | x ∈ projectiveLocus (fun i ↦ MvPolynomial.map (algebraMap k L) (fs i)) ∧ mapProjectiveCoordinates (Frob) x = x}

theorem fixedProjectiveLocus_count (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    (fixedProjectiveLocus (L := L) fs).ncard = (projectiveLocus fs).ncard := by
  let f := mapProjectiveCoordinates (n := n) (algebraMap k L)
  have image : fixedProjectiveLocus (L := L) fs = f '' projectiveLocus fs := by
    ext x
    constructor
    · rintro ⟨inL,fixed⟩
      obtain ⟨y,rfl⟩ := (projectiveFrobenius_fixed_iff (k := k) x).mp fixed
      exact ⟨y,(mapProjectiveCoordinates_mem _ hom y).mp inL,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(mapProjectiveCoordinates_mem _ hom y).mpr hy,(projectiveFrobenius_fixed_iff _).mpr ⟨y,rfl⟩⟩
  rw [image,Set.ncard_image_of_injective _ (mapProjectiveCoordinates_injective _)]

end DimensionGrowth.Marmon
