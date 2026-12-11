/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ParameterProjectiveLineCompactDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveFirstKummer

/-! The geometric projective-line trace with the full roots-of-unity sheaf,
for every order invertible in the residue field. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
variable (m : ℕ) (pos : 0 < m) (nonzero : (m : K) ≠ 0)

include nonzero in
omit [IsAlgClosed K] in
theorem lineOrderUnit : IsUnit (m : Γ(P,⊤)) := by
  let g := (Scheme.ΓSpecIso (.of K)).inv ≫ (lineBase K).appTop
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr nonzero).map g.hom

local notation "deg" => etalePicardDegreeEquiv K
local notation "delta" => Sheaf.H.δ (smallKummer_shortExact P m pos (lineOrderUnit K m nonzero)) 1 2 rfl

local instance (priority := 3000) : IsIntegral P := lineIntegral K
local instance (priority := 3000) : IsProper (lineBase K) := lineProper K
local instance (priority := 3000) : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
private theorem compactOfProper {X Y : Scheme} (f : X ⟶ Y) [IsProper f] [CompactSpace Y] :
    CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
local instance (priority := 3000) : CompactSpace P := compactOfProper (lineBase K)

theorem projectiveLineBrauer_zero : Subsingleton (Sheaf.H.{0} (etaleUnits P) 2) :=
  geometricCurve_units_H2 (lineBase K) (lineDimension K)

include pos nonzero in
/-- The degree of a line bundle identifies the Kummer quotient with the entire
degree-two cohomology group with `μ_m` coefficients. -/
def projectiveLineKummerTrace : Sheaf.H.{0} (etaleRoots P m) 2 ≃+ ZMod m := by
  let tors := fun (b : Sheaf.H.{0} (etaleUnits P) 2) (_ : m • b = 0) ↦ (projectiveLineBrauer_zero K).elim b 0
  let red := degreeReduction m (deg).toAddMonoidHom (p := (deg).symm 1) ((deg).apply_symm_apply 1)
    (fun a h ↦ ⟨0,by rw [smul_zero]; exact (deg).injective ((map_zero _).trans h.symm)⟩)
  exact (smallKummer_topEquiv P m pos (lineOrderUnit K m nonzero) tors).symm.trans red

/-- Normalization of the trace on every geometric Chern class. -/
theorem projectiveLineKummerTrace_chern (a : Sheaf.H.{0} (etaleUnits P) 1) :
    projectiveLineKummerTrace K m pos nonzero (delta a) = ((deg) a : ZMod m) := by
  let e := smallKummer_topEquiv P m pos (lineOrderUnit K m nonzero)
    (fun b _ ↦ (projectiveLineBrauer_zero K).elim b 0)
  let q : Sheaf.H.{0} (etaleUnits P) 1 ⧸ (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits P) 1) m).range :=
    QuotientAddGroup.mk a
  have normalize : delta a = e q := rfl
  rw [normalize]
  let red := degreeReduction m (deg).toAddMonoidHom (p := (deg).symm 1) ((deg).apply_symm_apply 1)
    (fun a h ↦ ⟨0,by rw [smul_zero]; exact (deg).injective ((map_zero _).trans h.symm)⟩)
  change red (e.symm (e q)) = _
  rw [e.symm_apply_apply]
  rfl

include pos nonzero in
/-- The degree-one geometric roots-of-unity cohomology vanishes at every invertible order. -/
theorem projectiveLineKummer_first : Subsingleton (Sheaf.H.{0} (etaleRoots P m) 1) := by
  let e := properEtaleGlobalUnits P (lineBase K)
  have powers (x : Sheaf.H.{0} (etaleUnits P) 0) : ∃ y, m • y = x := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((e x).toMul : K) pos
    have nz : a ≠ 0 := by rintro rfl; exact (e x).toMul.ne_zero (by simpa [zero_pow pos.ne'] using ha.symm)
    refine ⟨e.symm (Additive.ofMul (Units.mk0 a nz)),e.injective ?_⟩
    rw [map_nsmul,e.apply_symm_apply]
    exact congrArg Additive.ofMul (Units.ext ha)
  let T := smallKummer_firstTorsionEquiv P m pos (lineOrderUnit K m nonzero) powers
  have : Subsingleton (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits P) 1) m).ker := by
    apply subsingleton_of_forall_eq 0
    rintro ⟨x,hx⟩
    apply Subtype.ext
    apply (deg).injective
    change (deg) x = (deg) 0
    have mz : m • x = 0 := hx
    have z := congrArg (deg) mz
    rw [map_nsmul,map_zero,nsmul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast pos.ne') |>.trans (map_zero _).symm
  exact T.injective.subsingleton

end DimensionGrowth.EndpointOrthogonality
