/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PolarJets
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

structure General (F : Poly k n) (U : Ultrafilter (Vec k n)) : Prop where
  on : ∀ᶠ y in U, eval y F = 0
  avoid : ∀ {P : Poly k n}, ¬F ∣ P → ∀ᶠ y in U, eval y P ≠ 0

theorem General.divides {U : Ultrafilter (Vec k n)} (s : General F U)
    (h : ∀ᶠ y in U, eval y P = 0) : F ∣ P := by
  by_contra ne
  obtain ⟨_,a,b⟩ := (h.and (s.avoid ne)).exists
  exact b a

theorem existsGeneral [IsAlgClosed k] (irr : Irreducible F) :
    ∃ U, General F U := by
  let L : Filter (Vec k n) := {
    sets := {s | ∃ P : Poly k n, (¬ F ∣ P) ∧ ∀ y, eval y F = 0 → eval y P ≠ 0 → y ∈ s}
    univ_sets := ⟨1,fun h ↦ irr.not_isUnit (isUnit_of_dvd_one h),fun _ _ _ ↦ trivial⟩
    sets_of_superset := by
      rintro s t ⟨P,np,h⟩ le
      exact ⟨P,np,fun y hy py ↦ le (h y hy py)⟩
    inter_sets := by
      rintro s t ⟨P,np,h⟩ ⟨Q,nq,g⟩
      refine ⟨P*Q,fun dvd ↦ (irr.prime.dvd_or_dvd dvd).elim np nq,?_⟩
      intro y hy nz
      rw [map_mul] at nz
      exact ⟨h y hy (left_ne_zero_of_mul nz),g y hy (right_ne_zero_of_mul nz)⟩ }
  have ne : NeBot L := by
    rw [neBot_iff]
    intro e
    have empty : ∅ ∈ L := e ▸ (show ∅ ∈ (⊥ : Filter (Vec k n)) from Filter.mem_bot)
    obtain ⟨P,np,hit⟩ := empty
    let I : Ideal (Poly k n) := Ideal.span {F}
    haveI : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
    apply np
    apply Ideal.mem_span_singleton.mp
    change P ∈ I
    rw [← IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
    intro y hy
    exact Classical.byContradiction (fun nz ↦ hit y (hy F (Ideal.subset_span (by simp))) nz)
  obtain ⟨U,le⟩ := Ultrafilter.exists_le L
  exact ⟨U,le ⟨1,fun h ↦ irr.not_isUnit (isUnit_of_dvd_one h),fun y hy _ ↦ hy⟩,
    fun {P} np ↦ le ⟨P,np,fun y _ py ↦ py⟩⟩

theorem properPolar (hom : F.IsHomogeneous d) (lo : 0 < d) (irr : Irreducible F)
    (nz : polar F v ≠ 0) : ¬F ∣ polar F v := by
  intro dvd
  have de := totalDegree_le_of_dvd_of_isDomain dvd nz
  rw [hom.totalDegree irr.ne_zero,(homPolar hom v).totalDegree nz] at de
  omega

theorem General.normals {U : Ultrafilter (Vec k n)} (s : General F U)
    (hom : F.IsHomogeneous d) (lo : 0 < d) (irr : Irreducible F)
    (full : ∀ v, polar F v = 0 → v = 0) : spread U (gradientAt F) := by
  intro S ne
  obtain ⟨a,ha⟩ : ∃ a, a ∉ S := Set.not_subset.mp (show ¬ (Set.univ : Set (Vec k n)) ⊆ S by
    intro sub
    exact ne (top_unique fun x _ ↦ sub (Set.mem_univ x))) |>.imp fun _ h ↦ h.2
  obtain ⟨v,hv,nz⟩ := separate ha
  have pv : polar F v ≠ 0 := fun e ↦ nz (by rw [full v e,dotProduct_zero])
  filter_upwards [s.avoid (properPolar hom lo irr pv)] with y hit
  exact fun h ↦ hit ((Jdot F y v).trans (hv _ h))

end DimensionGrowth.SharpTest

