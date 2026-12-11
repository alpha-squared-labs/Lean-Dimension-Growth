/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzUniformPencilLisse
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilTwistedLineVanishing
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricBoundary

/-! Base change of the bounded arithmetic lisse open and the cardinality of
its actual geometric boundary on the compactification used for the pencil. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open EllipticArtinSchreier DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {D : Polynomial k}
local notation "d" => D.map (algebraMap k K)
local notation "geom" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))

/-- Every geometric compactification omits infinity and at most deg D finite
points, even when D has repeated roots. -/
theorem geometricPrincipalPunctures_le [IsAlgClosed K] (nz : D ≠ 0) :
    Nat.card (punctures K (parameterInclusion (d) ≫ parameterLineChart K)) ≤ D.natDegree + 1 := by
  classical
  have nd : (d) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr nz
  let e : {a : K // a ∈ (d).roots} ≃ ↥(d).roots.toFinset := Equiv.subtypeEquivRight fun _ ↦ Multiset.mem_toFinset.symm
  let idx : punctures K (parameterInclusion (d) ≫ parameterLineChart K) ≃ Option ↥(d).roots.toFinset := (Equiv.ofBijective _ (boundaryOfRoot_bijective K (d) nd)).symm.trans e.optionCongr
  rw [Nat.card_congr idx,Finite.card_option,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans ((d).card_roots'.trans (Polynomial.natDegree_map_le ..))) 1

variable [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r)

/-- The actual character sheaf on the base-changed line is lisse on this
same complemented set of points at every binary precision. -/
theorem twistsLisseOn.geometric (openD : P.twistsLisseOn D) (i level : ℕ) {R : Type} [CommRing R]
    [Algebra ℤ_[2] R] (θ : AddChar k R) :
    ((arithmeticPullback (parameterInclusion (d)) (ModuleCat.{0} R)).obj
      ((arithmeticPullback (geom) (ModuleCat.{0} R)).obj (P.finiteTwistedSheaf i level R θ))).IsLocallyConstantIn _
        (ModuleCat.isFG R) := by
  let M := ModuleCat.{0} R
  let F := P.finiteTwistedSheaf i level R θ
  obtain ⟨h,eq⟩ := pencilPrincipalOpen_baseChange (K := K) D
  have loc := arithmeticPullback_locallyConstant M h _ ((openD i level).2 R θ)
  let e := ((arithmeticPullbackComp M h (parameterInclusion D)).app F).symm ≪≫
    eqToIso (congrArg (fun v ↦ (arithmeticPullback v M).obj F) eq) ≪≫
    (arithmeticPullbackComp M (parameterInclusion (d)) (geom)).app F
  exact loc.of_iso e

/-- A fixed numerical complexity of the regular parameter open in ambient dimension n. -/
def pencilExceptionalDegree (n : ℕ) : ℕ := (quadricCubic_twistsLisse_uniform n).choose

/-- A single arithmetic regular open for every degree and precision, with a
uniform count of omitted points on each geometric compactification. -/
@[expose] def hasBoundedTwistPunctures (N : ℕ) : Prop :=
  ∃ D : Polynomial k, D ≠ 0 ∧ P.twistsLisseOn D ∧
    ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K],
      Nat.card (punctures K (parameterInclusion (D.map (algebraMap k K)) ≫ parameterLineChart K)) ≤ N + 1

theorem quadricCubic_boundedPunctures (n : ℕ) (k : Type) [Field k] [Fintype k]
    (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3) :
    (quadricCubic q f v hq hf).hasBoundedTwistPunctures (pencilExceptionalDegree n) := by
  obtain ⟨D,nz,deg,lc⟩ := (quadricCubic_twistsLisse_uniform n).choose_spec k q f v hq hf
  exact ⟨D,nz,lc,fun K _ _ _ ↦ (geometricPrincipalPunctures_le K nz).trans (Nat.add_le_add_right deg 1)⟩

end DimensionGrowth.Katz.ProjectivePencil
