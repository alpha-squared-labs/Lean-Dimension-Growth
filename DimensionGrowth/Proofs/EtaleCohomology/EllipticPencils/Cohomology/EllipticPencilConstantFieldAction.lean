/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricBoundary
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFibreFrobenius
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Constant field maps of the explicit projective line and its discriminant
open. The automorphism used for geometric Frobenius substitutes the inverse
of the q-power automorphism on constants and fixes the parameter. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial HomogeneousLocalization
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K L : Type} [Field k] [Field K] [Field L]
local notation "grade" => MvPolynomial.homogeneousSubmodule (Fin 2)
local notation:arg "Y" F:arg => (MvPolynomial.X 1 : MvPolynomial (Fin 2) F)

def coefficientGradedMap (i : k →+* K) : grade k →+*ᵍ grade K where
  toRingHom := MvPolynomial.map i
  map_mem hx := (MvPolynomial.mem_homogeneousSubmodule ..).2
    (((MvPolynomial.mem_homogeneousSubmodule ..).1 hx).map i)

theorem variable_mem_image (i : k →+* K) (a : Fin 2) :
    MvPolynomial.X a ∈ (HomogeneousIdeal.irrelevant (grade k)).map (coefficientGradedMap i) := by
  have h := HomogeneousIdeal.mem_irrelevant_of_mem (grade k) one_pos
    ((MvPolynomial.mem_homogeneousSubmodule ..).2 (MvPolynomial.isHomogeneous_X k a))
  exact (MvPolynomial.map_X i a) ▸
    (Ideal.mem_map_of_mem (coefficientGradedMap i).toRingHom h)

theorem coefficientGradedMap_irrelevant (i : k →+* K) :
    HomogeneousIdeal.irrelevant (grade K) ≤ (HomogeneousIdeal.irrelevant (grade k)).map (coefficientGradedMap i) := by
  have span : MvPolynomial.idealOfVars (Fin 2) K ≤
      ((HomogeneousIdeal.irrelevant (grade k)).map (coefficientGradedMap i)).toIdeal :=
    Ideal.span_le.mpr <| Set.range_subset_iff.mpr (variable_mem_image i)
  apply (HomogeneousIdeal.irrelevant_le (grade K)).mpr
  intro n pos x hx
  apply span
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) K), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have hom := (MvPolynomial.mem_homogeneousSubmodule n x).mp hx
  have e : Finsupp.degree d = n := by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hom (MvPolynomial.mem_support_iff.mp hd)
  omega

/-- Pullback on the two homogeneous coordinates changes their coefficients. -/
def projectiveFieldMap (i : k →+* K) : Proj (grade K) ⟶ Proj (grade k) :=
  Proj.map (coefficientGradedMap i) (coefficientGradedMap_irrelevant i)

private theorem projectiveMap_congr {a b : grade k →+*ᵍ grade K} (eq : a = b) {ha hb} :
    Proj.map a ha = Proj.map b hb := by subst b; rfl

theorem projectiveFieldMap_comp (i : k →+* K) (j : K →+* L) :
    projectiveFieldMap j ≫ projectiveFieldMap i = projectiveFieldMap (j.comp i) := by
  refine (Proj.map_comp (coefficientGradedMap i) (coefficientGradedMap j) _ _).symm.trans
    (projectiveMap_congr ?_)
  ext p : 1
  exact MvPolynomial.map_map i j p

theorem projectiveFieldMap_id : projectiveFieldMap (RingHom.id k) = 𝟙 _ := by
  refine (projectiveMap_congr (b := GradedRingHom.id (grade k)) ?_).trans Proj.map_id
  ext p : 1
  exact MvPolynomial.map_id p

def affineFieldMap (i : k →+* K) := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom i))

private theorem affineFieldMap_comp (i : k →+* K) (j : K →+* L) :
    affineFieldMap j ≫ affineFieldMap i = affineFieldMap (j.comp i) := by
  rw [affineFieldMap, affineFieldMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ Polynomial.map_map i j x))

private def chartEvalAt (s : MvPolynomial (Fin 2) K) (h : s = Y K) :
    Away (grade K) s →+* K[X] :=
  Away.lift (grade K) (chartPolynomial K) (h ▸ chartCoordinateUnit K)

private theorem chartEvalAt_mk {s : MvPolynomial (Fin 2) K} (h : s = Y K) (hs : s ∈ grade K 1)
    (n : ℕ) (a : MvPolynomial (Fin 2) K) (ha : a ∈ grade K (n • 1)) :
    chartEvalAt s h (Away.mk (grade K) hs n a ha) = chartPolynomial K a := by
  subst s
  exact chartEval_fraction K n a ha

private theorem chartAt_eq {s : MvPolynomial (Fin 2) K} (h : s = Y K) (hs : s ∈ grade K 1) :
    Spec.map (CommRingCat.ofHom (chartEvalAt s h)) ≫ Proj.awayι (grade K) s hs one_pos = parameterLineChart K := by
  subst s
  rfl

private theorem chartPolynomial_map (i : k →+* K) (p : MvPolynomial (Fin 2) k) :
    chartPolynomial K (MvPolynomial.map i p) = (chartPolynomial k p).map i := by
  have h := MvPolynomial.map_aeval_eq_aeval_map (S₁ := k[X]) (S₂ := K[X]) i (Polynomial.mapRingHom i)
    (by ext; simp) p ![(Polynomial.X : k[X]),1]
  have coordinates : (fun t : Fin 2 ↦ Polynomial.mapRingHom i (![(Polynomial.X : k[X]),1] t)) =
      ![(Polynomial.X : K[X]),1] := by
    funext t
    fin_cases t <;> simp
  rw [coordinates] at h
  exact h.symm

theorem projectiveFieldMap_chart (i : k →+* K) :
    parameterLineChart K ≫ projectiveFieldMap i = affineFieldMap i ≫ parameterLineChart k := by
  let f := coefficientGradedMap i
  let s := f (Y k)
  have h : s = Y K := MvPolynomial.map_X ..
  have natural : (chartEvalAt s h).comp (Away.map f (Y k)) =
      (Polynomial.mapRingHom i).comp (chartEval k) := by
    apply RingHom.ext
    intro x
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (grade k) (coordinate_homogeneous k) x
    rw [RingHom.comp_apply, Away.map_mk, chartEvalAt_mk, RingHom.comp_apply, chartEval_fraction]
    exact chartPolynomial_map i a
  rw [← chartAt_eq h (f.map_mem (coordinate_homogeneous k)), Category.assoc]
  change _ ≫ Proj.awayι _ _ _ _ ≫ Proj.map f _ = _
  rw [Proj.awayι_comp_map f _ one_pos (Y k) (coordinate_homogeneous k), ← Category.assoc, ← Spec.map_comp]
  change _ = (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom i))) ≫ _ ≫ _
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t) ≫ _) natural

variable {D : k[X]} {D' : K[X]} {D'' : L[X]}

def openFieldMap (i : k →+* K) (hi : D.map i = D') : parameterOpen D' ⟶ parameterOpen D :=
  let f := (algebraMap K[X] (Localization.Away D')).comp (Polynomial.mapRingHom i)
  have v : IsUnit (f D) := by
    change IsUnit (algebraMap K[X] (Localization.Away D') (D.map i))
    rw [hi]
    exact IsLocalization.Away.algebraMap_isUnit D'
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift D v))

theorem openFieldMap_inclusion (i : k →+* K) (hi : D.map i = D') :
    openFieldMap i hi ≫ parameterInclusion D = parameterInclusion D' ≫ affineFieldMap i := by
  unfold openFieldMap parameterInclusion affineFieldMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsLocalization.Away.lift_comp
  change IsUnit (algebraMap K[X] (Localization.Away D') (D.map i))
  rw [hi]
  exact IsLocalization.Away.algebraMap_isUnit D'

theorem openFieldMap_chart (i : k →+* K) (hi : D.map i = D') :
    openFieldMap i hi ≫ (parameterCompactification k D).j =
      (parameterCompactification K D').j ≫ projectiveFieldMap i := by
  change _ ≫ parameterInclusion D ≫ parameterLineChart k =
    (parameterInclusion D' ≫ parameterLineChart K) ≫ _
  rw [← Category.assoc, openFieldMap_inclusion, Category.assoc, Category.assoc, projectiveFieldMap_chart]

theorem openFieldMap_comp (i : k →+* K) (j : K →+* L) (hi : D.map i = D') (hj : D'.map j = D'')
    (hij : D.map (j.comp i) = D'') :
    openFieldMap j hj ≫ openFieldMap i hi = openFieldMap (j.comp i) hij := by
  apply (cancel_mono (parameterInclusion D)).mp
  rw [Category.assoc, openFieldMap_inclusion, ← Category.assoc, openFieldMap_inclusion,
    Category.assoc, affineFieldMap_comp, openFieldMap_inclusion]

theorem openFieldMap_id (hi : D.map (RingHom.id k) = D) : openFieldMap _ hi = 𝟙 _ := by
  apply (cancel_mono (parameterInclusion D)).mp
  rw [openFieldMap_inclusion, Category.id_comp]
  have idpoly : Polynomial.mapRingHom (RingHom.id k) = RingHom.id k[X] := RingHom.ext fun _ ↦ Polynomial.map_id
  have idmap : affineFieldMap (RingHom.id k) = 𝟙 _ := by
    unfold affineFieldMap
    rw [idpoly]
    exact Spec.map_id _
  rw [idmap, Category.comp_id]

/-- The automorphism induced by changing both homogeneous-coordinate coefficient rings. -/
def projectiveFieldIso (s : K ≃+* K) : Proj (grade K) ≅ Proj (grade K) where
  hom := projectiveFieldMap s.toRingHom
  inv := projectiveFieldMap s.symm.toRingHom
  hom_inv_id := by rw [projectiveFieldMap_comp, s.toRingHom_comp_symm_toRingHom, projectiveFieldMap_id]
  inv_hom_id := by rw [projectiveFieldMap_comp, s.symm_toRingHom_comp_toRingHom, projectiveFieldMap_id]

/-- The underlying scheme map applies the inverse coefficient automorphism
to the affine coordinate of a closed point. -/
theorem affineFieldMap_closedPoint (s : K ≃+* K) (a : K) :
    affineFieldMap s.toRingHom (parameterClosedPoint K a) = parameterClosedPoint K (s.symm a) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro p
  change (p.map s.toRingHom).eval a = 0 ↔ p.eval (s.symm a) = 0
  have eval : (p.map s.toRingHom).eval a = s (p.eval (s.symm a)) := by
    simpa using (Polynomial.eval_map_apply (p := p) s.toRingHom (s.symm a))
  rw [eval, map_eq_zero]

theorem projectiveFieldIso_closedPoint (s : K ≃+* K) (a : K) :
    (projectiveFieldIso s).hom (parameterLineChart K (parameterClosedPoint K a)) =
      parameterLineChart K (parameterClosedPoint K (s.symm a)) := by
  change (parameterLineChart K ≫ projectiveFieldMap s.toRingHom) (parameterClosedPoint K a) = _
  rw [projectiveFieldMap_chart]
  exact congrArg (parameterLineChart K) (affineFieldMap_closedPoint s a)

theorem projectiveFieldMap_chart_mem (i : k →+* K) (x : Proj (grade K)) :
    projectiveFieldMap i x ∈ Set.range (parameterLineChart k) ↔ x ∈ Set.range (parameterLineChart K) := by
  rw [parameterChart_mem_iff, parameterChart_mem_iff]
  change MvPolynomial.map i (Y k) ∉ x.asHomogeneousIdeal ↔ Y K ∉ x.asHomogeneousIdeal
  rw [MvPolynomial.map_X]

theorem projectiveFieldMap_open_mem (i : k →+* K) {D : k[X]} {D' : K[X]} (hi : D.map i = D') (x : Proj (grade K)) :
    projectiveFieldMap i x ∈ Set.range (parameterCompactification k D).j ↔
      x ∈ Set.range (parameterCompactification K D').j := by
  constructor
  · intro hx
    have hc : projectiveFieldMap i x ∈ Set.range (parameterLineChart k) := by
      obtain ⟨p,hp⟩ := hx
      exact ⟨parameterInclusion D p,hp⟩
    obtain ⟨p,rfl⟩ := (projectiveFieldMap_chart_mem i x).mp hc
    have hmap : projectiveFieldMap i (parameterLineChart K p) = parameterLineChart k (affineFieldMap i p) :=
      congrArg (fun f : Spec (.of K[X]) ⟶ Proj (grade k) ↦ f p) (projectiveFieldMap_chart i)
    have hp := (parameterLineChart_mem k D (affineFieldMap i p)).mp (hmap ▸ hx)
    apply (parameterLineChart_mem K D' p).mpr
    rw [← hi]
    exact hp
  · rintro ⟨p,rfl⟩
    exact ⟨openFieldMap i hi p, congrArg (fun f : parameterOpen D' ⟶ Proj (grade k) ↦ f p) (openFieldMap_chart i hi)⟩

/-- The punctured affine chart over the larger field is the scheme-theoretic
inverse image of the punctured chart over the smaller field. -/
theorem openFieldMap_isPullback (i : k →+* K) {D : k[X]} {D' : K[X]} (hi : D.map i = D') :
    IsPullback (openFieldMap i hi) (parameterCompactification K D').j
      (parameterCompactification k D).j (projectiveFieldMap i) := by
  change IsPullback (openFieldMap i hi) (parameterInclusion D' ≫ parameterLineChart K)
    (parameterInclusion D ≫ parameterLineChart k) (projectiveFieldMap i)
  apply IsOpenImmersion.isPullback (openFieldMap i hi) (parameterInclusion D' ≫ parameterLineChart K)
    (parameterInclusion D ≫ parameterLineChart k) (projectiveFieldMap i) (openFieldMap_chart i hi).symm
  ext x
  exact projectiveFieldMap_open_mem i hi x

private theorem openFieldMap_congr {i j : k →+* K} (eq : i = j)
    {hi : D.map i = D'} {hj : D.map j = D'} : openFieldMap i hi = openFieldMap j hj := by
  subst j
  rfl

/-- The induced automorphism of the principal open of an invariant polynomial. -/
def openFieldIso (s : K ≃+* K) {D : K[X]} (hs : D.map s.toRingHom = D)
    (ht : D.map s.symm.toRingHom = D) : parameterOpen D ≅ parameterOpen D where
  hom := openFieldMap s.toRingHom hs
  inv := openFieldMap s.symm.toRingHom ht
  hom_inv_id := by
    have h : D.map (s.toRingHom.comp s.symm.toRingHom) = D := by rw [s.toRingHom_comp_symm_toRingHom, Polynomial.map_id]
    exact (openFieldMap_comp _ _ ht hs h).trans ((openFieldMap_congr s.toRingHom_comp_symm_toRingHom).trans
      (openFieldMap_id Polynomial.map_id))
  inv_hom_id := by
    have h : D.map (s.symm.toRingHom.comp s.toRingHom) = D := by rw [s.symm_toRingHom_comp_toRingHom, Polynomial.map_id]
    exact (openFieldMap_comp _ _ hs ht h).trans ((openFieldMap_congr s.symm_toRingHom_comp_toRingHom).trans
      (openFieldMap_id Polynomial.map_id))

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
variable {k : Type} [Field k]
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ

/-- Pullback on constants for geometric Frobenius over the finite field. -/
abbrev geometricConstantFrobenius (k : Type) [Field k] [Fintype k] : Alg k ≃ₐ[k] Alg k :=
  (arithmeticFrobenius k (Alg k)).symm

theorem geometricConstantFrobenius_pow [Fintype k] (a : κ) :
    (geometricConstantFrobenius k a) ^ Fintype.card k = a := by
  simpa [arithmeticFrobenius] using
    (arithmeticFrobenius k κ).apply_symm_apply a

private theorem constants_fixed (s : κ ≃ₐ[k] κ) : s.toRingHom.comp inc = inc :=
  RingHom.ext s.commutes

variable (m d e : k)
local notation "D" => fixedSquareDiscriminant m d e
local notation "Dg" => fixedSquareDiscriminant (inc m) (inc d) (inc e)

theorem geometricDiscriminant_invariant (s : κ ≃ₐ[k] κ) : (Dg).map s.toRingHom = Dg := by
  rw [← geometricDiscriminant m d e, Polynomial.map_map, constants_fixed]

/-- Projection from the constant extension to the original projective line. -/
abbrev pencilLineProjection (k : Type) [Field k] := projectiveFieldMap (algebraMap k (Alg k))

/-- Projection to the original open of the given pencil. -/
abbrev pencilOpenProjection := openFieldMap inc (geometricDiscriminant m d e)

abbrev pencilLineConstantIso (s : κ ≃ₐ[k] κ) := projectiveFieldIso s.toRingEquiv

abbrev pencilOpenConstantIso (s : κ ≃ₐ[k] κ) :=
  openFieldIso s.toRingEquiv (geometricDiscriminant_invariant m d e s)
    (geometricDiscriminant_invariant m d e s.symm)

/-- On underlying closed points the inverse Frobenius on coefficients sends
the affine coordinate to its q-th power by contravariance. -/
theorem pencilLineFrobenius_closedPoint [Fintype k] (a : κ) :
    (pencilLineConstantIso (geometricConstantFrobenius k)).hom
      (parameterLineChart κ (parameterClosedPoint κ a)) =
        parameterLineChart κ (parameterClosedPoint κ (a ^ Fintype.card k)) := by
  apply (projectiveFieldIso_closedPoint (geometricConstantFrobenius k).toRingEquiv a).trans
  apply congrArg (fun b : κ ↦ parameterLineChart κ (parameterClosedPoint κ b))
  simp [geometricConstantFrobenius, arithmeticFrobenius]

theorem pencilLineConstantIso_projection (s : κ ≃ₐ[k] κ) :
    (pencilLineConstantIso s).hom ≫ pencilLineProjection k = pencilLineProjection k :=
  (projectiveFieldMap_comp _ _).trans (congrArg projectiveFieldMap (constants_fixed s))

theorem pencilOpenConstantIso_projection (s : κ ≃ₐ[k] κ) :
    (pencilOpenConstantIso m d e s).hom ≫ pencilOpenProjection m d e =
      pencilOpenProjection m d e := by
  have h : (D).map (s.toRingHom.comp inc) = Dg := by
    rw [constants_fixed s, geometricDiscriminant]
  exact (openFieldMap_comp inc s.toRingHom (geometricDiscriminant m d e)
    (geometricDiscriminant_invariant m d e s) h).trans (openFieldMap_congr (constants_fixed s))

theorem pencilConstantIso_chart (s : κ ≃ₐ[k] κ) :
    (pencilOpenConstantIso m d e s).hom ≫ (parameterCompactification κ Dg).j =
      (parameterCompactification κ Dg).j ≫ (pencilLineConstantIso s).hom :=
  openFieldMap_chart s.toRingHom (geometricDiscriminant_invariant m d e s)

theorem pencilProjection_chart :
    pencilOpenProjection m d e ≫ (parameterCompactification k D).j =
      (parameterCompactification κ Dg).j ≫ pencilLineProjection k :=
  openFieldMap_chart inc (geometricDiscriminant m d e)

/-- Base change of the open immersion along the geometric projection. -/
theorem pencilProjection_isPullback :
    IsPullback (pencilOpenProjection m d e) (parameterCompactification κ Dg).j
      (parameterCompactification k D).j (pencilLineProjection k) :=
  openFieldMap_isPullback inc (geometricDiscriminant m d e)

theorem pencilConstantIso_isPullback (s : κ ≃ₐ[k] κ) :
    IsPullback (pencilOpenConstantIso m d e s).hom (parameterCompactification κ Dg).j
      (parameterCompactification κ Dg).j (pencilLineConstantIso s).hom :=
  openFieldMap_isPullback s.toRingHom (geometricDiscriminant_invariant m d e s)

end DimensionGrowth.FixedSquareEllipticOpen
