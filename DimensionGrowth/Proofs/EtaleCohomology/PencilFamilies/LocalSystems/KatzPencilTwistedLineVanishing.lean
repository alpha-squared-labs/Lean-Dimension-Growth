/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzTwistedLisseCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzFinitePadicSheafComparison
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilTwistedCompact
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricBoundary

/-! The full affine parameter line in Katz Corollary 14. The good open
is chosen for the untwisted arithmetic direct images, and the top compact
group vanishes for the residual twist at every binary precision, including singular members. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleSpecialization EtaleCompactSections.ParameterProjectiveLine
open DimensionGrowth.Fourier EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
  {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ) (S : Type) [Field S] [Finite S] [CharP S 2]
local notation "geom" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "M" => ModuleCat.{0} S
local notation "N" => ModuleCat.{0} ℤ_[2]
local notation "T" m:arg => (directImageTower 2 P.projection i).obj (op m)

omit [Fintype k] [IsAlgClosed K] in
theorem pencilPrincipalOpen_baseChange (D : Polynomial k) :
    ∃ h : parameterOpen (D.map (algebraMap k K)) ⟶ parameterOpen D,
      h ≫ parameterInclusion D = parameterInclusion (D.map (algebraMap k K)) ≫ (geom) := by
  let f := Polynomial.mapRingHom (algebraMap k K)
  let m := IsLocalization.Away.map (Localization.Away D) (Localization.Away (f D)) f D
  refine ⟨Spec.map (CommRingCat.ofHom m),?_⟩
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change m (algebraMap (Polynomial k) (Localization.Away D) a) =
    algebraMap (Polynomial K) (Localization.Away (f D)) (f a)
  exact IsLocalization.map_eq _ _

private theorem finitePrincipalComplement (D : Polynomial K) (nz : D ≠ 0) :
    Finite (punctures K (parameterInclusion D ≫ parameterLineChart K)) ∧
    Finite {x : Spec (.of (Polynomial K)) // x ∉ Set.range (parameterInclusion D)} := by
  classical
  have : Finite {a : K // a ∈ D.roots} := Finite.of_injective
    (fun a : {x : K // x ∈ D.roots} ↦ (⟨a.val,Multiset.mem_toFinset.mpr a.property⟩ : ↥D.roots.toFinset))
    (fun _ _ e ↦ Subtype.ext (congrArg (fun a : ↥D.roots.toFinset ↦ (a.val : K)) e))
  have finite : Finite (punctures K (parameterInclusion D ≫ parameterLineChart K)) :=
    Finite.of_surjective _ (boundaryOfRoot_bijective K D nz).surjective
  let lift (x : {x : Spec (.of (Polynomial K)) // x ∉ Set.range (parameterInclusion D)}) :
      punctures K (parameterInclusion D ≫ parameterLineChart K) :=
    ⟨parameterLineChart K x.val, fun ⟨y,hy⟩ ↦ x.property ⟨y,(parameterLineChart K).isOpenEmbedding.injective hy⟩⟩
  exact ⟨finite,Finite.of_injective lift fun x y e ↦
    Subtype.ext ((parameterLineChart K).isOpenEmbedding.injective (congrArg (fun t : punctures K (parameterInclusion D ≫ parameterLineChart K) ↦ t.val) e))⟩

/-- The actual residual twist of the proper pencil has zero second compact
cohomology on the whole geometric affine line under the wild action bound. -/
theorem hasTrivialFiniteWildAction.twistedLineCompactTwo {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] [NeZero (2 : K)] [NeZero (2 : GenericPoint K)]
    (h : P.hasTrivialFiniteWildAction p) (ψ : AddChar k S) (nt : ψ ≠ 1) (level : ℕ := 0) :
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) S 2).obj
      ((arithmeticPullback (geom) (M)).obj (P.residualTwistedSheaf i S ψ level))) := by
  obtain ⟨D,nz,all⟩ := properLine_towerPrincipalLisse P.projection 2
  obtain ⟨g,hg⟩ := pencilPrincipalOpen_baseChange (K := K) D
  let d := D.map (algebraMap k K)
  have nd : d ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr nz
  have : IsDomain (Localization.Away d) := Localization.Away.isDomain nd
  have : IrreducibleSpace (parameterOpen d) := PrimeSpectrum.irreducibleSpace
  obtain ⟨fp,fa⟩ := finitePrincipalComplement d nd
  let u := parameterInclusion d
  let e := (arithmeticPullbackComp (N) g (parameterInclusion D)).app (T level)
  have lc := towerLevel_finiteLisse_of_cyclic 2 P.projection (parameterInclusion D) i level (all level i).2
  have actual := (arithmeticPullback_locallyConstant (N) g _ lc).of_iso e.symm
  rw [hg] at actual
  exact h.actualTwistedLineCompactTwo P i S u ψ nt (P.residualTwistedSheaf_finiteLisse i S _ ψ actual)

/-- Top compact vanishing for all finite binary-field twists of every coefficient level of this
pencil on every geometric affine parameter line. -/
@[expose] def residualTopVanishes (P : ProjectivePencil k n r) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] (S : Type) [Field S] [Finite S] [CharP S 2]
    (level i : ℕ) (ψ : AddChar k S), ψ ≠ 1 →
    let base := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) S 2).obj
      ((arithmeticPullback base (ModuleCat.{0} S)).obj (P.residualTwistedSheaf i S ψ level)))

theorem residualTopVanishes.atCharacter (h : P.residualTopVanishes)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] (S : Type) [Field S] [Finite S] [CharP S 2]
    (level i : ℕ) (ψ : AddChar k S) (nt : ψ ≠ 1) :
    let base := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
    Subsingleton ((fourierCompactModuleFunctor (parameterLineChart K) S 2).obj
      ((arithmeticPullback base (ModuleCat.{0} S)).obj (P.residualTwistedSheaf i S ψ level))) :=
  h K S level i ψ nt

/-- A cutoff depending only on the number of affine variables suffices
for every quadric–cubic pencil, every degree, every geometric base field
and every nontrivial additive character over a finite binary field. -/
theorem quadricCubic_twistedLineCompactTwo_uniform (n : ℕ) :
    ∃ cutoff : ℕ, ∀ (k : Type) [Field k] [Fintype k], cutoff < ringChar k →
      ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3),
        (quadricCubic Q F v hq hf).residualTopVanishes := by
  obtain ⟨cutoff,wild⟩ := quadricCubic_finiteWildAction_uniform n
  refine ⟨max 2 cutoff,?_⟩
  intro k _ _ large Q F v hq hf K _ _ _ S _ _ _ level i ψ nt
  let p := ringChar k
  have prime := (FiniteField.card k p).choose_spec.1
  have : Fact p.Prime := ⟨prime⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  have odd : 2 < p := (le_max_left ..).trans_lt large
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero (Nat.ne_of_gt odd)⟩
  have : NeZero (2 : K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (NeZero.ne (2:k))⟩
  have : NeZero (2 : GenericPoint K) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (GenericPoint K))).mpr (NeZero.ne (2:k))⟩
  exact (wild k ((le_max_right ..).trans_lt large) Q F v hq hf).twistedLineCompactTwo _ i S ψ nt level

end DimensionGrowth.Katz.ProjectivePencil
