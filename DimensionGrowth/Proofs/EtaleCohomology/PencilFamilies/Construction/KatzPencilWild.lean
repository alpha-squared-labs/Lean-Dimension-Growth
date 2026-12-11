/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilBettiBound
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperStalkWild
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzValuationWild

/-! Uniform wild-inertia triviality for the proper pencil used by Katz.
The cutoff only involves the cardinality bound on binary geometric fibre
cohomology. The statement includes parameters in local function fields. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.Katz.ProjectivePencil
open AffineEtaleStalk EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n r : ℕ}

/-- The canonical rational action on every stalk is trivial on each
subgroup whose open normal quotients are p-groups. -/
@[expose] def hasTrivialWildAction (P : ProjectivePencil k n r) (p : ℕ) : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [NeZero (2 : Ω)] (a : Polynomial k →+* K) (W : Subgroup Gal(Ω/K)),
    (∀ U : OpenNormalSubgroup W, IsPGroup p (W ⧸ U.toSubgroup)) →
    ∀ (i : ℕ) (g : W), rationalStalkMap 2 (directImageTower 2 P.projection i) (pointMap a g.val) = 𝟙 _

/-- The site-point action on the integral finite-coefficient stalks,
before passing to the inverse limit. -/
@[expose] def hasTrivialFiniteWildAction (P : ProjectivePencil k n r) (p : ℕ) : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    [NeZero (2 : Ω)] (a : Polynomial k →+* K) (W : Subgroup Gal(Ω/K)),
    (∀ U : OpenNormalSubgroup W, IsPGroup p (W ⧸ U.toSubgroup)) →
    ∀ (i m : ℕ) (g : W), stalkAction a ((directImageTower 2 P.projection i).obj (Opposite.op m)) g.val = 1

/-- For every site point and finite precision, one prime-to-p exponent
annihilates the action of every automorphism of its coefficient field. -/
@[expose] def hasPrimeToStalkExponent (P : ProjectivePencil k n r) (p : ℕ) : Prop :=
  ∀ (K Ω : Type) [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [NeZero (2 : Ω)]
    (a : Polynomial k →+* K) (i m : ℕ), ∃ e : ℕ, p.Coprime e ∧ ∀ g : Gal(Ω/K),
      stalkAction a ((directImageTower 2 P.projection i).obj (Opposite.op m)) (g^e) = 1

/-- The binary Betti bound supplies a common characteristic cutoff over
arbitrary fields, including the geometric coefficient field of the pencil. -/
theorem quadricCubic_primeToStalkExponent_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], N < ringChar k →
      ∀ (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3),
      (quadricCubic q f v hq hf).hasPrimeToStalkExponent (ringChar k) := by
  obtain ⟨D,bound⟩ := quadricCubic_binaryCard_uniform n
  refine ⟨max 2 D,?_⟩
  intro k _ large q f v hq hf K Ω _ _ _ _ _ a i m
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k (Nat.ne_of_gt ((Nat.zero_le _).trans_lt large))⟩
  let s := Spec.map (CommRingCat.ofHom ((algebraMap K Ω).comp a))
  let Ω' := AlgebraicClosure Ω
  let s' := Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ s
  have : NeZero (2 : Ω') := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap Ω Ω')).mpr (NeZero.ne (2:Ω))⟩
  exact properStalk_primeToExponent a (quadricCubic q f v hq hf).projection i
    ((bound k q f v hq hf Ω' s' i).trans_lt ((le_max_right ..).trans_lt large))
    ((le_max_left ..).trans_lt large).ne m

/-- The cardinality bound gives the same wild-inertia cutoff for every
finite precision, also after extending the coefficient field. -/
theorem quadricCubic_finiteWildAction_overField (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k], N < ringChar k →
      ∀ (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3),
      (quadricCubic q f v hq hf).hasTrivialFiniteWildAction (ringChar k) := by
  obtain ⟨N,bound⟩ := quadricCubic_primeToStalkExponent_uniform n
  refine ⟨N,?_⟩
  intro k _ large q f v hq hf K Ω _ _ _ _ _ _ a W pro i m g
  exact properStalkWild_of_primeToExponent a (quadricCubic q f v hq hf).projection W pro i m
    (bound k large q f v hq hf K Ω a i m) g

/-- The finite-field form used in the arithmetic pencil estimates. -/
theorem quadricCubic_finiteWildAction_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3),
      (quadricCubic q f v hq hf).hasTrivialFiniteWildAction (ringChar k) := by
  obtain ⟨N,hN⟩ := quadricCubic_finiteWildAction_overField n
  exact ⟨N,fun k _ _ ↦ hN k⟩

/-- Passing to the integral inverse limit and then extending scalars preserves
the identity action on an element of wild inertia. -/
theorem hasTrivialFiniteWildAction.rational {P : ProjectivePencil k n r} {p : ℕ}
    (h : P.hasTrivialFiniteWildAction p) : P.hasTrivialWildAction p := by
  intro K Ω _ _ _ _ _ _ a W pro i g
  let F := directImageTower 2 P.projection i
  have fixed : Functor.whiskerLeft F (pointMap a g.val).sheafFiber =
      𝟙 (F ⋙ (geometricPoint (Ω := Ω) a).sheafFiber (A := ModuleCat.{0} ℤ_[2])) := by
    apply NatTrans.ext
    funext m
    exact ModuleCat.hom_ext (h K Ω a W pro i m.unop g)
  have integral : adicStalkMap 2 F (pointMap a g.val) = 𝟙 _ := by
    change Limits.lim.map _ = _
    rw [fixed,CategoryTheory.Functor.map_id]
    rfl
  change (ModuleCat.extendScalars (algebraMap ℤ_[2] ℚ_[2])).map (adicStalkMap 2 F (pointMap a g.val)) = _
  rw [integral, CategoryTheory.Functor.map_id]

/-- A common characteristic threshold works in all cohomological degrees,
for every direction and all possibly singular quadric-cubic pencils. -/
theorem quadricCubic_wildAction_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3),
      (quadricCubic q f v hq hf).hasTrivialWildAction (ringChar k) := by
  obtain ⟨N,hN⟩ := quadricCubic_finiteWildAction_uniform n
  exact ⟨N,fun k _ _ large q f v hq hf ↦ (hN k large q f v hq hf).rational⟩

open scoped WithZero in
/-- At a normalized prolongation in residue characteristic p this is the
first lower ramification subgroup of the separable generic field. -/
theorem hasTrivialWildAction.valuation {P : ProjectivePencil k n r} {p : ℕ} [Fact p.Prime]
    (h : P.hasTrivialWildAction p) {K Ω : Type} [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
    [IsGalois K Ω] [NeZero (2 : Ω)] (a : Polynomial k →+* K)
    (w : ∀ L : FiniteGaloisIntermediateField K Ω, Valuation L ℤᵐ⁰)
    (normalized : ∀ L, Function.Surjective (w L))
    [∀ L, CharP (IsLocalRing.ResidueField (w L).valuationSubring) p]
    (i : ℕ) (g : valuationRamification w 1) :
    rationalStalkMap 2 (directImageTower 2 P.projection i) (pointMap a g.val) = 𝟙 _ :=
  h K Ω a _ (valuationWild_proP w normalized) i g

end DimensionGrowth.Katz.ProjectivePencil
