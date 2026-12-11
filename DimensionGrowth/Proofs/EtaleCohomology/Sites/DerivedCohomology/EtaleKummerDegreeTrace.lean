/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleModTwoRoots

/-! The degree trace on constant mod-two cohomology of a complete curve,
given the Picard and Brauer calculations on its small étale site.
Its value on a Kummer class is the parity of the integral degree. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

variable {M : Type*} [AddCommGroup M]

/-- Subtract a multiple of a degree-one class to land in degree zero.
Divisibility there is sufficient to test divisibility in the full group. -/
theorem degree_multiple_iff (n : ℕ) (deg : M →+ ℤ) {p : M} (one : deg p = 1)
    (divide : ∀ z, deg z = 0 → ∃ w, n • w = z) (x : M) :
    (deg x : ZMod n) = 0 ↔ ∃ y, n • y = x := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨b,hb⟩
    let y := b • p
    have ey : deg (n • y) = deg x := by rw [map_nsmul,show deg y = b by simp [y,one],nsmul_eq_mul,hb]
    obtain ⟨z,hz⟩ := divide (x - n • y) (by rw [map_sub,ey,sub_self])
    exact ⟨z+y,by rw [nsmul_add,hz,sub_add_cancel]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨deg y, by rw [map_nsmul,nsmul_eq_mul]⟩

def degreeReduction (n : ℕ) (deg : M →+ ℤ) {p : M} (one : deg p = 1)
    (divide : ∀ z, deg z = 0 → ∃ w, n • w = z) :
    (M ⧸ (nsmulAddMonoidHom (α := M) n).range) ≃+ ZMod n := by
  let f := (Int.castRingHom (ZMod n)).toAddMonoidHom.comp deg
  apply quotientMultiplesEquiv n f _ (degree_multiple_iff n deg one divide)
  intro a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
  exact ⟨b • p, by change (deg (b • p) : ZMod n) = _; simp [one]⟩

@[simp] theorem degreeReduction_mk (n : ℕ) (deg : M →+ ℤ) {p : M} (one : deg p = 1)
    (divide : ∀ z, deg z = 0 → ∃ w, n • w = z) (x : M) :
    degreeReduction n deg one divide (QuotientAddGroup.mk x) = (deg x : ZMod n) := rfl

private theorem trace_transport {F Q Y Z : Type*} [AddCommGroup F] [AddCommGroup Q]
    [AddCommGroup Y] [AddCommGroup Z] (a : F ≃+ Y) (h : Q ≃+ Y) (d : Q ≃+ Z) (q : Q) :
    (a.trans (h.symm.trans d)) (a.symm (h q)) = d q := by simp

variable (S : Scheme.{0}) (two : IsUnit (2 : Γ(S,⊤)))
local notation "G" => etaleUnits S
set_option quotPrecheck false in
local notation "H" F:arg j:arg => Sheaf.H.{0} F j
set_option quotPrecheck false in
local notation "F₂" => (constantSheaf S.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2))
local notation "short" => smallKummer_shortExact S 2 (by decide) two

/-- The Kummer boundary written with constant coefficients. -/
def modTwoChernClass : H G 1 →+ H (F₂) 2 :=
  (Sheaf.H.map (etaleModTwoRootsIso S two).inv 2).comp (Sheaf.H.δ short 1 2 rfl)

/-- For a smooth complete geometric curve, the missing geometric inputs
in this calculation are its étale Picard degree, a degree-one class,
2-divisibility of degree zero, and absence of 2-torsion in H²(G_m). -/
def modTwoTopDegree (two : IsUnit (2 : Γ(S,⊤))) (deg : H G 1 →+ ℤ)
    {p : H G 1} (one : deg p = 1) (divide : ∀ z, deg z = 0 → ∃ w, 2 • w = z)
    (brauer : ∀ b : H G 2, 2 • b = 0 → b = 0) : H (F₂) 2 ≃+ ZMod 2 := by
  let E := (Sheaf.functorH.{0} S.smallEtaleTopology 2).mapIso (etaleModTwoRootsIso S two)
  let boundary := smallKummer_topEquiv S 2 (by decide) two brauer
  exact E.addCommGroupIsoToAddEquiv.trans (boundary.symm.trans (degreeReduction 2 deg one divide))

/-- Normalization of the trace. In particular it sends a degree-one
point class to one. -/
theorem modTwoTopDegree_chern (deg : Sheaf.H.{0} (etaleUnits S) 1 →+ ℤ)
    {p : Sheaf.H.{0} (etaleUnits S) 1} (one : deg p = 1)
    (divide : ∀ z, deg z = 0 → ∃ w, 2 • w = z)
    (brauer : ∀ b : Sheaf.H.{0} (etaleUnits S) 2, 2 • b = 0 → b = 0)
    (x : Sheaf.H.{0} (etaleUnits S) 1) :
    modTwoTopDegree S two deg one divide brauer (modTwoChernClass S two x) = (deg x : ZMod 2) := by
  let E := (Sheaf.functorH.{0} S.smallEtaleTopology 2).mapIso (etaleModTwoRootsIso S two)
  let a := E.addCommGroupIsoToAddEquiv
  let h := smallKummer_topEquiv S 2 (by decide) two brauer
  let tr := degreeReduction 2 deg one divide
  let q : Sheaf.H.{0} (etaleUnits S) 1 ⧸ (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits S) 1) 2).range :=
    QuotientAddGroup.mk x
  have hc : modTwoChernClass S two x = a.symm (h q) := rfl
  change (a.trans (h.symm.trans tr)) (modTwoChernClass S two x) = _
  exact (congrArg (a.trans (h.symm.trans tr)) hc).trans
    ((trace_transport a h tr q).trans (degreeReduction_mk 2 deg one divide x))

end DimensionGrowth.EtaleCompactSections
