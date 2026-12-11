/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentPlaneGradient
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.OrdinaryTaylorExpansion
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuadraticSyzygy
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! Restrict the divided Taylor equation to a saturated two-dimensional
direction plane in the global short frame. Its special fibre has a nonzero
linear or quadratic term. All three generic coordinate widths still refer
to that frame. -/

@[expose] public noncomputable section
open NumberField Matrix MvPolynomial
namespace DimensionGrowth

private def rowPolynomial {R : Type} [CommRing R] {n : ℕ} (v : Vec R n) : Poly R n :=
  ∑ i, C (v i)*X i

private theorem rowPolynomial_homogeneous {R : Type} [CommRing R] {n : ℕ} (v : Vec R n) :
    (rowPolynomial v).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X (v j) j

private theorem rowPolynomial_value {R E : Type} [CommRing R] [Field E] {n : ℕ}
    (φ : R →+* E) (v : Vec R n) (z : Vec E n) : eval z (map φ (rowPolynomial v)) = (φ ∘ v) ⬝ᵥ z := by
  simp [rowPolynomial,dotProduct]

private def planePullback {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 2) R)
    (g : Poly R 3) : Poly R 2 := aeval (fun i ↦ rowPolynomial (M i)) g

private theorem planePullback_homogeneous {R : Type} [CommRing R] (M : Matrix (Fin 3) (Fin 2) R)
    {g : Poly R 3} {d : ℕ} (hg : g.IsHomogeneous d) : (planePullback M g).IsHomogeneous d := by
  simpa only [planePullback,one_mul] using hg.aeval _ (fun i ↦ rowPolynomial_homogeneous (M i))

private theorem planePullback_value {R E : Type} [CommRing R] [Field E] (φ : R →+* E)
    (M : Matrix (Fin 3) (Fin 2) R) (g : Poly R 3) (z : Vec E 2) :
    eval z (map φ (planePullback M g)) = eval (M.map φ *ᵥ z) (map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [planePullback]
  | add g h hg hh => simpa only [planePullback,map_add] using congrArg₂ (· + ·) hg hh
  | mul_X g i hg =>
    simp only [planePullback,map_mul,aeval_X,map_X,eval_X,rowPolynomial_value] at hg ⊢
    rw [hg]; rfl

private theorem binaryForm_zeroDirection {k : Type} [Field k] [IsAlgClosed k] (g : Poly k 2)
    {e : ℕ} (pos : 0 < e) (hg : g.IsHomogeneous e) : ∃ v : Vec k 2, v ≠ 0 ∧ eval v g = 0 := by
  by_contra! none
  have rel := binaryForms_relPrime g g (fun x hx _ ↦ by_contra fun nx ↦ none x nx hx)
  have unit := rel (dvd_refl g) (dvd_refl g)
  have zero : eval (0 : Vec k 2) g = 0 := by simpa [zero_pow pos.ne'] using hg.eval_smul (0:k) (0 : Vec k 2)
  exact (unit.map (eval (0 : Vec k 2))).ne_zero zero

/-- On a full-rank reduced plane either the divided gradient survives, or
the quadratic Taylor part survives. In the latter case the plane maps
injectively to the original tangent plane, on which a binary cubic has a
geometric zero. Ordinariness excludes simultaneous vanishing there. -/
private theorem planeTaylor_nonzero {R k : Type} [CommRing R] [Field k]
    (red : R →+* k) (A : Matrix (Fin 3) (Fin 3) R) (V : Matrix (Fin 3) (Fin 2) R)
    (d u : Vec R 3) (q c : Poly R 3) (hc : c.IsHomogeneous 3)
    (plane : Function.Injective (V.map red).mulVec)
    (tangent : (red ∘ d) ᵥ* A.map red = 0)
    (normal : ∀ v : Vec k 3, A.map red *ᵥ v = 0 → (red ∘ u) ⬝ᵥ v = 0 → v = 0)
    (ordinary : let ι := (algebraMap k (Alg k)).comp red
      ∀ y : Vec (Alg k) 3, (ι ∘ d) ⬝ᵥ y = 0 → eval y (map ι q) = 0 → eval y (map ι c) = 0 → y = 0) :
    map red (rowPolynomial (u ᵥ* V)) ≠ 0 ∨ map red (planePullback (A*V) q) ≠ 0 := by
  by_contra! van
  let D := A*V
  let g := algebraMap k (Alg k)
  let ι := g.comp red
  have du (x : Vec k 2) : (red ∘ u) ⬝ᵥ (V.map red *ᵥ x) = 0 := by
    have zero := congrArg (eval x) van.1
    rw [rowPolynomial_value,map_zero] at zero
    rw [dotProduct_mulVec,← funext (red.map_vecMul V u)]
    exact zero
  have inj : Function.Injective (D.map red).mulVec := by
    apply (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_) : Function.Injective (D.map red).mulVecLin)
    intro x hx
    change D.map red *ᵥ x = 0 at hx
    rw [show D = _ from rfl,Matrix.map_mul,← mulVec_mulVec] at hx
    exact plane ((normal _ hx (du x)).trans (mulVec_zero _).symm)
  have geoInj : Function.Injective (D.map ι).mulVec := Matrix.mulVec_injective_iff.mpr
    ((linearIndependent_algebraMap_comp_iff (S := Alg k) (v := (D.map red).col)).mpr
      (Matrix.mulVec_injective_iff.mp inj))
  obtain ⟨z,nz,cz⟩ := binaryForm_zeroDirection (map ι (planePullback D c)) (by decide : 0 < 3)
    ((planePullback_homogeneous D hc).map ι)
  rw [planePullback_value] at cz
  have qz : eval (D.map ι *ᵥ z) (map ι q) = 0 := by
    rw [← planePullback_value,show map ι (planePullback D q) = map g (map red (planePullback D q)) from (MvPolynomial.map_map ..).symm,
      van.2,map_zero,map_zero]
  have tang : (ι ∘ d) ᵥ* A.map ι = 0 := by
    funext i
    have h := g.map_vecMul (A.map red) (red ∘ d) i
    rw [tangent] at h
    exact h.symm.trans (map_zero _)
  have dz : (ι ∘ d) ⬝ᵥ (D.map ι *ᵥ z) = 0 := by
    rw [show D = _ from rfl,Matrix.map_mul,← mulVec_mulVec,dotProduct_mulVec,tang,zero_dotProduct]
  exact nz (geoInj ((ordinary _ dz qz cz).trans (mulVec_zero _).symm))

/-- The integral plane polynomial for x = a + (ρ/p) AVz. A unit pivot p
clears the inverse plane graph. Its reduction has degree one or two and
it vanishes at every parameter giving an original point on the surface. -/
theorem TangentResidueFrame.planeTaylorModel {K k : Type} [Field K] [NumberField K] [Field k]
    {red : 𝓞 K →+* k} (sur : Function.Surjective red) {f : Poly (𝓞 K) 3} {a : Vec (𝓞 K) 3}
    (F : TangentResidueFrame red f a) (deg : f.totalDegree ≤ 3) (on : eval a f = 0)
    (smooth : (fun i ↦ red (eval a (pderiv i f))) ≠ 0)
    (ordinary : let ι := (algebraMap k (Alg k)).comp red
      ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v+ι ∘ a) (map ι f) ≠ 0)
    (V : Matrix (Fin 3) (Fin 2) (𝓞 K)) (plane : Function.Injective (V.map red).mulVec)
    (p : 𝓞 K) (pivot : red p ≠ 0) :
    ∃ H : Poly (𝓞 K) 2, H.totalDegree ≤ 3 ∧ 1 ≤ (map red H).totalDegree ∧ (map red H).totalDegree ≤ 2 ∧
      let φ := algebraMap (𝓞 K) K
      ∀ z : Vec K 2, eval ((F.ρ/φ p) • ((F.A*V).map φ *ᵥ z) + φ ∘ a) (map φ f) = 0 →
        eval z (map φ H) = 0 := by
  let d (i : Fin 3) := eval a (pderiv i f)
  let g := affineTranslate a f
  let q := homogeneousComponent 2 g
  let c := homogeneousComponent 3 g
  let D := F.A*V
  obtain ⟨t,u,ut,scale,normal⟩ := F.dividedGradient sur smooth
  let b := F.b*p
  let L := C (b^2)*rowPolynomial (u ᵥ* V)
  let Q := C (t*b)*planePullback D q
  let G := C (t*F.π)*planePullback D c
  let H := L+Q+G
  have hl : L.IsHomogeneous 1 := (rowPolynomial_homogeneous _).C_mul _
  have hq : Q.IsHomogeneous 2 := (planePullback_homogeneous D (homogeneousComponent_mem 2 g)).C_mul _
  have hc : G.IsHomogeneous 3 := (planePullback_homogeneous D (homogeneousComponent_mem 3 g)).C_mul _
  have degree : H.totalDegree ≤ 3 := (totalDegree_add ..).trans (max_le
    ((totalDegree_add ..).trans (max_le (hl.totalDegree_le.trans (by decide)) (hq.totalDegree_le.trans (by decide)))) hc.totalDegree_le)
  have ub : red b ≠ 0 := (red.map_mul F.b p) ▸ mul_ne_zero F.unit pivot
  have reduction : map red H = map red L + map red Q := by simp [H,G,F.ram]
  have linearPart (E : Type) [Field E] (φ : 𝓞 K →+* E) :
      map φ (homogeneousComponent 1 g) = linForm (φ ∘ d) := by
    rw [boundary_map_homogeneousComponent,show map φ g = affineTranslate (φ ∘ a) (map φ f) from affineTranslate_map ..,
      translatedCubic_linearPart]
    congr 1
    funext i
    rw [pderiv_map,← map_eval]
    rfl
  have nonzero := planeTaylor_nonzero red F.A V d u q c (homogeneousComponent_mem 3 g) plane F.tangent normal (by
    intro ι y hy hq hc
    have l : eval y (map ι (homogeneousComponent 1 g)) = 0 := by
      rw [linearPart]; simpa [linForm,dotProduct] using hy
    apply ordinaryTaylor_noCommon red f a deg on ordinary y
    all_goals rw [geometric,MvPolynomial.map_map]; assumption)
  have positive : 1 ≤ (map red H).totalDegree := by
    by_contra! low
    have zero (i : ℕ) (pos : 0 < i) := homogeneousComponent_eq_zero (φ := map red H) (n := i) (by omega)
    rcases nonzero with first | second
    · have h := zero 1 (by decide)
      rw [reduction,map_add,homogeneousComponent_of_mem (hl.map red),homogeneousComponent_of_mem (hq.map red)] at h
      simp [L,ub,first] at h
    · have h := zero 2 (by decide)
      rw [reduction,map_add,homogeneousComponent_of_mem (hl.map red),homogeneousComponent_of_mem (hq.map red)] at h
      simp [Q,ub,ut,D,second] at h
  refine ⟨H,degree,positive,reduction ▸ (totalDegree_add ..).trans
    (max_le ((hl.map red).totalDegree_le.trans (by decide)) (hq.map red).totalDegree_le),?_⟩
  intro φ z hit
  let y := D.map φ *ᵥ z
  let stretch := F.ρ/φ p
  have np : φ p ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (fun h ↦ pivot (h ▸ red.map_zero))
  have stretchNonzero : stretch ≠ 0 := div_ne_zero F.nz np
  have bp : stretch*φ b = φ F.π := by
    change (F.ρ/φ p)*φ (F.b*p) = φ F.π
    rw [map_mul,← (show φ F.b*F.ρ = φ F.π from F.scale)]
    field_simp
  have dz : φ t * ((φ ∘ d) ⬝ᵥ y) = φ F.π*((φ ∘ (u ᵥ* V)) ⬝ᵥ z) := by
    have h : φ t • ((φ ∘ d) ᵥ* F.A.map φ) = φ F.π • (φ ∘ u) := funext fun j ↦ by
      simpa only [Pi.smul_apply,smul_eq_mul,map_mul,φ.map_vecMul,Function.comp_apply] using congrArg φ (congrFun scale j)
    change φ t*((φ ∘ d) ⬝ᵥ (F.A*V).map φ *ᵥ z) = _
    rw [Matrix.map_mul,← mulVec_mulVec,dotProduct_mulVec,← smul_eq_mul,← smul_dotProduct,h,
      smul_dotProduct,dotProduct_mulVec,← funext (φ.map_vecMul V u)]
    rfl
  have decomp := congrArg (map (σ := Fin 3) φ) (translatedCubic_parts f a deg on).2
  change map φ g = map φ (homogeneousComponent 1 g+q+c) at decomp
  have translated : eval (stretch • y) (map φ g) = 0 := by
    rw [show map φ g = affineTranslate (φ ∘ a) (map φ f) from affineTranslate_map ..,affineTranslate_eval]
    exact hit
  rw [decomp,map_add,map_add,map_add,map_add,((homogeneousComponent_mem 1 g).map φ).eval_smul,
    ((homogeneousComponent_mem 2 g).map φ).eval_smul,((homogeneousComponent_mem 3 g).map φ).eval_smul,
    pow_one,linearPart] at translated
  have lin : eval y (linForm (φ ∘ d)) = (φ ∘ d) ⬝ᵥ y := by simp [linForm,dotProduct]
  rw [lin] at translated
  change eval z (map φ (L+Q+G)) = 0
  simp only [L,Q,G,map_add,map_mul,map_pow,map_C,eval_C,rowPolynomial_value,planePullback_value]
  change φ b^2*((φ ∘ (u ᵥ* V)) ⬝ᵥ z) + φ t*φ b*eval y (map φ q) + φ t*φ F.π*eval y (map φ c) = 0
  apply mul_left_cancel₀ (pow_ne_zero 2 stretchNonzero)
  rw [mul_zero]
  linear_combination φ t * φ b * translated - (stretch*φ b)*dz +
    (stretch*φ b*((φ ∘ (u ᵥ* V)) ⬝ᵥ z) - stretch^2*φ t*eval y (map φ c))*bp

end DimensionGrowth
