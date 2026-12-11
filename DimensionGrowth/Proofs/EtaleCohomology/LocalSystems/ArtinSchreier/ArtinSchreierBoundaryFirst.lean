/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLinePicard
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveFirstKummer
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteBoundaryFirst
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierParameterLocalization

/-! Binary first cohomology of the projective line and the boundary
description for the open in the Artin--Schreier generator coordinate. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)]
local notation "X₀" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local instance : IsIntegral X₀ := lineIntegral K
local instance : IsProper (lineBase K) := lineProper K

/-- Kummer and the integral étale Picard degree kill the ordinary binary
first group of the line in the generator coordinate. -/
theorem projectiveLine_modTwoFirst_zero : Subsingleton (Sheaf.H.{0} (constantModTwoAbelian X₀) 1) := by
  let e := properModTwoFirstPicardTorsion X₀ (lineBase K)
  let deg := etalePicardDegreeEquiv K
  have no : Subsingleton (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits X₀) 1) 2).ker := by
    apply subsingleton_of_forall_eq 0
    intro x
    apply Subtype.ext
    apply deg.injective
    have h : 2 • x.val = 0 := x.property
    have n : 2 • deg x.val = 0 := by rw [←map_nsmul,h,map_zero]
    have two : (2:ℤ) * deg x.val = 0 := by simpa only [nsmul_eq_mul,Nat.cast_ofNat] using n
    simpa using (show deg x.val = 0 from (mul_eq_zero.mp two).resolve_left (by decide))
  exact e.injective.subsingleton

variable {U : Scheme.{0}}
local notation "M" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "loc" j:arg => compactConstantLocalization j M

/-- Every class of the punctured line is a boundary class. The only
relations are restrictions of degree-zero global constant sections. -/
def projectiveLine_compactModTwoFirst_boundaryQuotient
    (j : U ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) [IsOpenImmersion j] :
    (Sheaf.H.{0} (loc j).X₃ 0 ⧸ (Sheaf.H.map (loc j).g 0).range) ≃+
      compactCohomology j (constantModTwoModule U) 1 := by
  let exactSeq := compactConstantLocalization_shortExact j M
  let δ := Sheaf.H.δ exactSeq 0 1 rfl
  have z : Subsingleton (Sheaf.H.{0} (loc j).X₂ 1) := projectiveLine_modTwoFirst_zero K
  have sur : Function.Surjective δ := fun x ↦ Sheaf.H.longSequence_exact₁ exactSeq x (z.elim _ 0) rfl
  have ker : δ.ker = (Sheaf.H.map (loc j).g 0).range := by
    exact AddSubgroup.ext fun a ↦ (ShortComplex.ab_exact_iff_function_exact _).mp
      (Sheaf.H.longSequence_exact₃' exactSeq 0 1 rfl) a
  exact (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective δ sur)

section ArtinSchreier
variable (k : Type) [Field k] [Fintype k] [Algebra k K]
local notation "q" => Fintype.card k
local notation "T" => (X^q-X : K[X])

omit [IsAlgClosed K] [NeZero (2:K)] [Algebra k K] in
theorem generatorPolynomial_comp_ne_zero (D : K[X]) (nz : D ≠ 0) : D.comp T ≠ 0 := by
  intro h
  have c := (Polynomial.comp_eq_zero_iff.mp h).resolve_left nz
  have z : (T).natDegree = 0 := (congrArg Polynomial.natDegree c.2).trans (natDegree_C _)
  rw [natDegree_X_pow_sub_X Fintype.one_lt_card] at z
  exact Fintype.card_ne_zero z

/-- Each distinct finite puncture has one free orbit of translates of its
geometric Artin--Schreier roots. No multiplicity of the discriminant enters. -/
def artinSchreierBoundaryRoots (D : K[X]) (nz : D ≠ 0) :
    ({b : K // b ∈ D.roots} × k) ≃ {z : K // z ∈ (D.comp T).roots} := by
  choose σ hσ using ArtinSchreierTwist.exists_root k K
  let val (x : {b : K // b ∈ D.roots} × k) := σ x.1.val + algebraMap k K x.2
  have evalVal (x) : (val x)^q-val x=x.1.val :=
    (ArtinSchreierTwist.fibre_translations (k := k) x.1.val (hσ _) _).mpr
      ⟨x.2,rfl,fun a ha ↦ (algebraMap k K).injective (add_left_cancel ha.symm)⟩
  have mem (z : K) : z ∈ (D.comp T).roots ↔ z^q-z ∈ D.roots := by
    rw [Polynomial.mem_roots (generatorPolynomial_comp_ne_zero K k D nz),Polynomial.mem_roots nz]
    simp [Polynomial.IsRoot]
  let f (x : {b : K // b ∈ D.roots} × k) : {z : K // z ∈ (D.comp T).roots} :=
    ⟨val x,(mem _).mpr ((evalVal x).symm ▸ x.1.property)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    have hv : val (x,i) = val (y,j) := congrArg Subtype.val he
    have hb : x = y := Subtype.ext ((evalVal (x,i)).symm.trans
      ((congrArg (fun u ↦ u^q-u) hv).trans (evalVal (y,j))))
    subst y
    exact Prod.ext rfl ((algebraMap k K).injective (add_left_cancel hv))
  · intro z
    let b : {t : K // t ∈ D.roots} := ⟨z.val^q-z.val, (mem _).mp z.property⟩
    obtain ⟨a,ha,_⟩ := (ArtinSchreierTwist.fibre_translations (k:=k) b.val (hσ _) z.val).mp rfl
    exact ⟨(b,a),Subtype.ext ha.symm⟩

/-- The source line has one geometric point at infinity, and a full additive
orbit of boundary points for each distinct root of the base polynomial. -/
def artinSchreierGeneratorBoundary (D : K[X]) (nz : D ≠ 0) :
    Option ({b : K // b ∈ D.roots} × k) ≃
      {x : X₀ // x ∉ Set.range (parameterCompactification K (D.comp T)).j} :=
  (Equiv.optionCongr (artinSchreierBoundaryRoots K k D nz)).trans
    (Equiv.ofBijective _ (boundaryOfRoot_bijective K (D.comp T) (generatorPolynomial_comp_ne_zero K k D nz)))

local notation "coverRing" D:arg => ArtinSchreierTwist.Cover k
  (algebraMap K[X] (Localization.Away D) X)

/-- The actual open covering curve is compactified in the generator coordinate
via the isomorphism sending the original parameter to the additive polynomial. -/
def generatorCompactOpen (D : K[X]) : Spec (.of (coverRing D)) ⟶ X₀ :=
  let e := (ArtinSchreierTwist.parameterCover_localization k D).choose
  Spec.map e.toCommRingCatIso.inv ≫ (parameterCompactification K (D.comp T)).j

instance generatorCompactOpen_isOpenImmersion (D : K[X]) : IsOpenImmersion (generatorCompactOpen K k D) := by
  dsimp only [generatorCompactOpen]
  infer_instance

omit [IsAlgClosed K] [NeZero (2:K)] [Algebra k K] in
theorem generatorCompactOpen_range (D : K[X]) :
    Set.range (generatorCompactOpen K k D) = Set.range (parameterCompactification K (D.comp T)).j := by
  let e := (ArtinSchreierTwist.parameterCover_localization k D).choose
  let f := Spec.map e.toCommRingCatIso.inv
  have sur : Function.Surjective f := (Scheme.homeoOfIso (asIso f)).surjective
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨f x,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := sur x
    exact ⟨a,rfl⟩

/-- The boundary parametrization for the compactification of the actual
Artin--Schreier cover, with the source written in its original coordinate ring. -/
def generatorCompactOpen_boundaryEquiv (D : K[X]) (nz : D ≠ 0) :
    Option ({b : K // b ∈ D.roots} × k) ≃ {x : X₀ // x ∉ Set.range (generatorCompactOpen K k D)} :=
  (artinSchreierGeneratorBoundary K k D nz).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [generatorCompactOpen_range])

/-- The dimension problem on the constant binary covering group can be
computed from degree-zero boundary sections in the generator compactification. -/
def generatorCompactFirst_boundaryQuotient (D : K[X]) :
    let j := generatorCompactOpen K k D
    (Sheaf.H.{0} (loc j).X₃ 0 ⧸ (Sheaf.H.map (loc j).g 0).range) ≃+
      compactCohomology j (constantModTwoModule (Spec (.of (coverRing D)))) 1 :=
  projectiveLine_compactModTwoFirst_boundaryQuotient K _

/-- After normalizing a boundary function to zero at the single fixed
infinite point, the finite part has one regular orbit per distinct root.
This subspace imposes the translation character on those orbits. -/
def boundaryCharacterFunctions {F : Type} [Field F] (χ : AddChar k F) (D : K[X]) :
    Submodule F (Option ({b : K // b ∈ D.roots} × k) → F) where
  carrier := {f | f none = 0 ∧ ∀ b (a t : k), f (some (b,a+t)) = χ t * f (some (b,a))}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact ⟨by simp [hf.1,hg.1],fun b a t ↦ by simp [hf.2 b a t,hg.2 b a t,mul_add]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨by simp [hf.1],fun b a t ↦ by simp [hf.2 b a t,mul_left_comm]⟩

/-- Evaluation at one point of each finite orbit identifies its
character space with one copy of the coefficient field per base puncture. -/
def boundaryCharacterEquiv {F : Type} [Field F] (χ : AddChar k F) (D : K[X]) :
    boundaryCharacterFunctions K k χ D ≃ₗ[F] ({b : K // b ∈ D.roots} → F) where
  toFun f b := f.val (some (b,0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun z ↦ z.elim 0 (fun v ↦ χ v.2 * g v.1),rfl,fun b a t ↦ by
    simp [AddChar.map_add_eq_mul,mul_left_comm,mul_assoc]⟩
  left_inv f := by
    apply Subtype.ext
    funext z
    cases z with
    | none => exact f.property.1.symm
    | some x => simpa using (f.property.2 x.1 0 x.2).symm
  right_inv g := funext fun b ↦ by simp

omit [IsAlgClosed K] [NeZero (2:K)] [Fintype k] [Algebra k K] in
theorem boundaryCharacter_finrank {F : Type} [Field F] (χ : AddChar k F) (D : K[X]) :
    Module.finrank F (boundaryCharacterFunctions K k χ D) = Nat.card {b : K // b ∈ D.roots} := by
  classical
  let := Fintype.ofFinite {b : K // b ∈ D.roots}
  rw [(boundaryCharacterEquiv K k χ D).finrank_eq,Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

end ArtinSchreier

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections.ParameterProjectiveLine
variable {k F : Type} [Field k] [Field F]

/-- The boundary character space has dimension one less than the actual
number of distinct parameter punctures used in the Swan formula. -/
theorem boundaryCharacter_finrank_add_one (χ : AddChar k F) (D : k[X]) :
    Module.finrank F (boundaryCharacterFunctions (Alg k) k χ (D.map (algebraMap k (Alg k)))) + 1 =
      (kloostermanPunctures D).card := by
  classical
  let := Fintype.ofFinite {b : Alg k // b ∈ (D.map (algebraMap k (Alg k))).roots}
  have eq := Fintype.card_congr (Equiv.ofBijective _ (punctureOfRoot_bijective D))
  simpa only [boundaryCharacter_finrank,Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe] using eq

end DimensionGrowth.FixedSquareEllipticOpen
