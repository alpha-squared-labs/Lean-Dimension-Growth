/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveEtaleParameterDerivative
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveEtaleContactProduct
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveSmoothContactLocus

/-! The moving marked points live in independent copies of an étale
curve chart. Their incidence equations are regular functions on that
product. Inverting their differential determinant gives a genuine open
image in the chart of the simply marked point. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] public noncomputable section

namespace DimensionGrowth.CurveInterpolation
open MvPolynomial KaehlerDifferential Module AlgebraicGeometry

variable {k A ι : Type} [Field k] [CommRing A] [Algebra k A] [Algebra (Polynomial k) A]
  [IsScalarTower k (Polynomial k) A] [Algebra.Etale (Polynomial k) A] [Fintype ι] [DecidableEq ι]

local notation "B" => contactParameterRing A ι
/-- The ambient ring with its scalar structure from the simple marked
point, via the coefficient and position variables. -/
def parameterContactAmbient (k A ι : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra (Polynomial k) A] : Type := etaleContactProduct k A ι

local notation "W" => parameterContactAmbient k A ι

instance : CommRing W := inferInstanceAs (CommRing (etaleContactProduct k A ι))
instance : Algebra B W := inferInstanceAs (Algebra B (etaleContactProduct k A ι))
instance : Algebra A W := ((algebraMap B W).comp (algebraMap A B)).toAlgebra
instance : Algebra k W := ((algebraMap A W).comp (algebraMap k A)).toAlgebra
instance : IsScalarTower A B W := IsScalarTower.of_algebraMap_eq' rfl
instance : IsScalarTower k A W := IsScalarTower.of_algebraMap_eq' rfl
instance : Algebra.Etale B W := etaleContactProduct_etale

/-- The simple mark is the base point and every double mark is its own
actual point of the étale chart. -/
def parameterMarkedMap : Option ι → A →+* W :=
  Option.elim' ((algebraMap B W).comp (algebraMap A B)) etaleContactPosition

/-- The coefficient with which an interpolating regular function occurs
in the universal section. -/
def parameterCoefficient (j : Option ι) : W := algebraMap B W (X (Sum.inl j))

/-- The universal section evaluated at a marked point in the product. -/
def parameterMarkedValue (d : A) (w : Option ι → A) (i : Option ι) : W :=
  parameterMarkedMap i d + ∑ j, parameterCoefficient j * parameterMarkedMap i (w j)

/-- The intrinsic value and first-order contact equations on the product. -/
def parameterContactEquations (d : A) (w : Option ι → A) : Option ι ⊕ ι → W :=
  Sum.elim (parameterMarkedValue d w) (fun i ↦ parameterMarkedValue
    (etaleParameterDerivative (k := k) d) (fun j ↦ etaleParameterDerivative (k := k) (w j)) (some i))

omit [IsScalarTower k (Polynomial k) A] [Algebra.Etale (Polynomial k) A] [Fintype ι] in
/-- The double-mark derivative field is the derivative with respect to
the variable attached to that factor of the étale product. -/
theorem parameterMarkedMap_t (i : ι) :
    parameterMarkedMap (k := k) (some i) (algebraMap (Polynomial k) A Polynomial.X) =
      algebraMap B W (X (Sum.inr i)) := by
  exact (etaleContactPosition_parameter (k := k) (A := A) i Polynomial.X).trans
    (congrArg (algebraMap B (etaleContactProduct k A ι)) (Polynomial.aeval_X _))

/-- The equations have a genuine common zero at the section with double
factors. The chosen rational marked points and all zero coefficients are
recovered by the resulting product point. -/
theorem exists_parameterContact_seed (a b : A) (w : Option ι → A)
    (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k) (hx : x a = 0) (hy : ∀ i, y i b = 0) :
    ∃ ψ : W →+* k, (∀ v, ψ (parameterMarkedMap none v) = x v) ∧
      (∀ i v, ψ (parameterMarkedMap (some i) v) = y i v) ∧
      (∀ j, ψ (parameterCoefficient j) = 0) ∧
      ∀ j, ψ (parameterContactEquations (a * b ^ 2) w j) = 0 := by
  obtain ⟨ψ₀,h₀,h₁,h₂⟩ := exists_etaleContactProduct_seed x y (fun _ ↦ 0)
  let ψ : W →+* k := ψ₀
  have hx' (v : A) : ψ (parameterMarkedMap none v) = x v := h₀ v
  have hy' (i : ι) (v : A) : ψ (parameterMarkedMap (some i) v) = y i v := h₁ i v
  have hc (j : Option ι) : ψ (parameterCoefficient j) = 0 := h₂ j
  refine ⟨ψ,hx',hy',hc,fun j ↦ ?_⟩
  cases j with
  | inl i => cases i <;> simp [parameterContactEquations,parameterMarkedValue,hc,hx',hy',hx,hy]
  | inr i => simp [parameterContactEquations,parameterMarkedValue,hc,hy',Derivation.leibniz,sq,hy]

section Differential

/-- Differential basis on the ambient product, obtained from the
independent polynomial coordinates by its étale map. -/
def parameterProductBasis : Basis (Option ι ⊕ ι) W Ω[W⁄A] := by
  have : Algebra.Etale B W := etaleContactProduct_etale
  exact kaehlerBasisOfFormallyEtale A B W (mvPolynomialBasis A _)

private def parameterPartial (l : Option ι ⊕ ι) : Derivation A W W :=
  ((parameterProductBasis (k := k) (A := A)).coord l).compDer (D A W)

omit [IsScalarTower k (Polynomial k) A] in
private lemma parameterPartial_coordinate (l j : Option ι ⊕ ι) :
    parameterPartial (k := k) (A := A) l (algebraMap B W (X j)) = if j = l then 1 else 0 := by
  classical
  have : Algebra.Etale B W := etaleContactProduct_etale
  change (parameterProductBasis (k := k) (A := A)).repr (D A W (algebraMap B W (X j))) l = _
  rw [← KaehlerDifferential.map_D A A B W,parameterProductBasis,kaehlerBasisOfFormallyEtale_repr_map,
    mvPolynomialBasis_repr_D_X,Finsupp.single_apply]
  split <;> simp_all

omit [IsScalarTower k (Polynomial k) A] in
private lemma parameterPartial_simple (l : Option ι ⊕ ι) (v : A) :
    parameterPartial l (parameterMarkedMap (k := k) none v) = 0 := by
  change parameterPartial l (algebraMap B W (algebraMap A B v)) = 0
  rw [← IsScalarTower.algebraMap_apply]
  exact Derivation.map_algebraMap _ _


private def parameterPositionAlgHom (i : ι) : A →ₐ[k] W :=
  { etaleContactPosition i with
    commutes' := fun r ↦ by
      change etaleContactPosition i (algebraMap k A r) = _
      rw [IsScalarTower.algebraMap_apply k (Polynomial k) A]
      exact (etaleContactPosition_parameter (k := k) (A := A) i (Polynomial.C r)).trans
        (congrArg (algebraMap B (etaleContactProduct k A ι)) (Polynomial.aeval_C _ _)) }

private lemma parameterPartial_double (l : Option ι ⊕ ι) (i : ι) (v : A) :
    parameterPartial l (parameterMarkedMap (k := k) (some i) v) =
      (if Sum.inr i = l then 1 else 0) * parameterMarkedMap (some i) (etaleParameterDerivative (k := k) v) := by
  let δ := parameterPartial (k := k) (A := A) l
  have h := etaleParameter_chainRule (parameterPositionAlgHom (k := k) (A := A) i)
    (δ.restrictScalars k) v
  change δ (parameterMarkedMap (some i) v) =
    δ (parameterMarkedMap (some i) (algebraMap (Polynomial k) A Polynomial.X)) *
      parameterMarkedMap (some i) (etaleParameterDerivative (k := k) v) at h
  rw [parameterMarkedMap_t,parameterPartial_coordinate] at h
  exact h

omit [IsScalarTower k (Polynomial k) A] in
/-- At zero coefficients the derivative of a marked value consists of
the derivative of its constant part and one evaluation of a direction
for each coefficient coordinate. -/
private lemma parameterPartial_value (l : Option ι ⊕ ι) (i : Option ι)
    (d : A) (w : Option ι → A) (ψ : W →+* k)
    (hc : ∀ j, ψ (parameterCoefficient j) = 0) :
    ψ (parameterPartial l (parameterMarkedValue d w i)) =
      ψ (parameterPartial l (parameterMarkedMap i d)) +
        ∑ j, (if Sum.inl j = l then 1 else 0) * ψ (parameterMarkedMap i (w j)) := by
  simp only [parameterMarkedValue,map_add,map_sum,Derivation.leibniz,smul_eq_mul,map_mul,hc,
    zero_mul,zero_add]
  simp [parameterCoefficient,parameterPartial_coordinate,apply_ite,mul_comm]

/-- The Jacobian of the actual moving-point equations at zero coefficients
is the interpolation determinant times the product of the second
derivatives at the doubled points. -/
theorem parameterContactEquations_det (d : A) (w : Option ι → A) (ψ : W →+* k)
    (hc : ∀ j, ψ (parameterCoefficient j) = 0)
    (slopes : ∀ i, ψ (parameterMarkedMap (some i) (etaleParameterDerivative (k := k) d)) = 0) :
    ψ (contactDifferentialDet parameterProductBasis (parameterContactEquations d w)) =
      (Matrix.of fun l i : Option ι ↦ ψ (parameterMarkedMap i (w l))).det *
      ∏ i : ι, ψ (parameterMarkedMap (some i) (etaleParameterDerivative (k := k) (etaleParameterDerivative (k := k) d))) := by
  classical
  let M : Matrix (Option ι ⊕ ι) (Option ι ⊕ ι) k := Matrix.of fun l j ↦
    ψ (parameterPartial l (parameterContactEquations d w j))
  have det : ψ (contactDifferentialDet parameterProductBasis (parameterContactEquations d w)) = M.det := by
    rw [contactDifferentialDet,Basis.det_apply,RingHom.map_det]
    rfl
  rw [det,← Matrix.fromBlocks_toBlocks M]
  have aa : M.toBlocks₁₁ = Matrix.of fun l i : Option ι ↦ ψ (parameterMarkedMap i (w l)) := by
    ext l i
    cases i <;> simp [M,Matrix.toBlocks₁₁,parameterContactEquations,parameterPartial_value _ _ _ _ ψ hc,
      parameterPartial_simple,parameterPartial_double,Finset.sum_ite_eq']
  have cc : M.toBlocks₂₁ = 0 := by
    ext l i
    cases i <;> simp [M,Matrix.toBlocks₂₁,parameterContactEquations,parameterPartial_value _ _ _ _ ψ hc,
      parameterPartial_simple,parameterPartial_double,slopes,apply_ite]
  have dd : M.toBlocks₂₂ = Matrix.diagonal (fun i ↦ ψ (parameterMarkedMap (some i)
      (etaleParameterDerivative (k := k) (etaleParameterDerivative (k := k) d)))) := by
    ext l i
    by_cases e : l = i
    · subst i
      simp [M,Matrix.toBlocks₂₂,parameterContactEquations,parameterPartial_value _ _ _ _ ψ hc,
        parameterPartial_double]
    · simp [M,Matrix.toBlocks₂₂,parameterContactEquations,parameterPartial_value _ _ _ _ ψ hc,
        parameterPartial_double, e, Ne.symm e]
  rw [aa,cc,dd,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal]

end Differential

/-- The second derivative of a function with an explicitly squared
factor, evaluated at one of the zeros of that factor. -/
theorem squareContact_secondDerivative (a b : A) (y : A →ₐ[k] k) (zero : y b = 0) :
    let D := etaleParameterDerivative (k := k) (A := A)
    y (D (D (a * b ^ 2))) = 2 * y a * (y (D b)) ^ 2 := by
  dsimp only
  simp [sq,Derivation.leibniz,smul_eq_mul,zero]
  ring

/-- The interpolation determinant and the second derivatives of the moving
section give explicit open conditions on the product of marked points. -/
def markedSeparant (d : A) (w : Option ι → A) : W :=
  let D := etaleParameterDerivative (k := k) (A := A)
  (Matrix.of fun l i : Option ι ↦ parameterMarkedMap i (w l)).det *
    ∏ i : ι, parameterMarkedValue (D (D d)) (fun j ↦ D (D (w j))) (some i)

/-- An invertible evaluation matrix and transverse simple/double factors
produce a Zariski neighborhood of the simple point. Every rational point
in it is the simple zero of one section with all the indicated doubled
zeros on the actual chart. -/
theorem exists_open_parameterContact_nonzeroDirections [IsAlgClosed k] [NeZero (2 : k)]
    (a b : A) (w : Option ι → A) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k)
    (simple : x a = 0) (double : ∀ i, y i b = 0)
    (away : ∀ i, y i a ≠ 0) (transverse : ∀ i, y i (etaleParameterDerivative (k := k) b) ≠ 0)
    (independent : (Matrix.of fun l j : Option ι ↦ j.elim (x (w l)) (fun i ↦ y i (w l))).det ≠ 0) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (c : Option ι → k),
          let g := a * b ^ 2 + ∑ j, c j • w j
          let D := etaleParameterDerivative (k := k) (A := A)
          (∀ i, ∃ l, Option.elim' x' y' i (w l) ≠ 0) ∧ Function.Injective (Option.elim' x' y') ∧ x' g = 0 ∧
          ∀ i, y' i g = 0 ∧ y' i (D g) = 0 ∧ y' i (D (D g)) ≠ 0 := by
  have : Algebra.Smooth A W := .comp A B W
  let d := a * b ^ 2
  let D := etaleParameterDerivative (k := k) (A := A)
  let bW := parameterProductBasis (k := k) (A := A) (ι := ι)
  let F := parameterContactEquations (k := k) d w
  obtain ⟨V,hV⟩ := exists_open_smooth_contact_fibres_away bW F (markedSeparant d w)
  obtain ⟨ψ,hx,hy,hc,hF⟩ := exists_parameterContact_seed a b w x y simple double
  have slopes (i : ι) : ψ (parameterMarkedMap (some i) (D d)) = 0 := by
    rw [hy]
    simp [D,d,sq,Derivation.leibniz,double]
  have eval (l j : Option ι) : ψ (parameterMarkedMap j (w l)) =
      j.elim (x (w l)) (fun i ↦ y i (w l)) := by cases j <;> simp [hx,hy]
  have nd : ψ (contactDifferentialDet bW F) ≠ 0 := by
    rw [parameterContactEquations_det d w ψ hc slopes]
    simp only [eval,hy]
    apply mul_ne_zero independent
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [show d = a * b ^ 2 from rfl,squareContact_secondDerivative a b (y i) (double i)]
    exact mul_ne_zero (mul_ne_zero (NeZero.ne _) (away i)) (pow_ne_zero _ (transverse i))
  have hs : ψ (markedSeparant d w) ≠ 0 := by
    rw [markedSeparant,map_mul,RingHom.map_det,map_prod]
    apply mul_ne_zero
    · convert independent using 1
      congr 1
      ext l i
      exact eval l i
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simp only [parameterMarkedValue,map_add,map_sum,map_mul,hc,zero_mul,Finset.sum_const_zero,
        add_zero,hy]
      rw [show d = a * b ^ 2 from rfl,squareContact_secondDerivative a b (y i) (double i)]
      exact mul_ne_zero (mul_ne_zero (NeZero.ne _) (away i)) (pow_ne_zero _ (transverse i))
  refine ⟨V,(hV x.toRingHom).mpr ⟨ψ,RingHom.ext hx,hF,nd,hs⟩,?_⟩
  intro x' hx'
  obtain ⟨θ,base,zero,-,sep⟩ := (hV x'.toRingHom).mp hx'
  let y' (i : ι) : A →ₐ[k] k :=
    { θ.comp (parameterPositionAlgHom (k := k) i).toRingHom with
      commutes' := fun r ↦ by
        change θ ((parameterPositionAlgHom (k := k) i) (algebraMap k A r)) = r
        rw [AlgHom.commutes,IsScalarTower.algebraMap_apply k A W]
        exact (RingHom.congr_fun base (algebraMap k A r)).trans (x'.commutes r) }
  let c (j : Option ι) := θ (parameterCoefficient (k := k) (A := A) j)
  have simpleMark (v : A) : θ (parameterMarkedMap none v) = x' v := RingHom.congr_fun base v
  have doubleMark (i : ι) (v : A) : θ (parameterMarkedMap (some i) v) = y' i v := rfl
  rw [markedSeparant,map_mul,RingHom.map_det,map_prod] at sep
  obtain ⟨det',second⟩ := mul_ne_zero_iff.mp sep
  have ev' (i l : Option ι) : θ (parameterMarkedMap i (w l)) = Option.elim' x' y' i (w l) := by
    cases i <;> simp only [Option.elim',simpleMark,doubleMark]
  refine ⟨y',c,?_,?_,?_,fun i ↦ ⟨?_,?_,?_⟩⟩
  · intro i
    by_contra! allZero
    apply det'
    exact Matrix.det_eq_zero_of_column_eq_zero i (fun l ↦ (ev' i l).trans (allZero l))
  · intro i j h
    by_contra ne
    apply det'
    apply Matrix.det_zero_of_column_eq ne
    intro l
    change θ (parameterMarkedMap i (w l)) = θ (parameterMarkedMap j (w l))
    rw [ev',ev',h]
  · simpa [F,parameterContactEquations,parameterMarkedValue,simpleMark,c,d,smul_eq_mul] using zero (Sum.inl none)
  · simpa [F,parameterContactEquations,parameterMarkedValue,doubleMark,c,d,smul_eq_mul] using zero (Sum.inl (some i))
  · simpa [F,parameterContactEquations,parameterMarkedValue,doubleMark,c,d,smul_eq_mul] using zero (Sum.inr i)
  · simpa [parameterMarkedValue,doubleMark,c,d,smul_eq_mul] using
      (Finset.prod_ne_zero_iff.mp second i (Finset.mem_univ i))

/-- The moving marks of a nonsingular contact section are distinct. -/
theorem exists_open_distinct_parameterContact [IsAlgClosed k] [NeZero (2 : k)]
    (a b : A) (w : Option ι → A) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k)
    (simple : x a = 0) (double : ∀ i, y i b = 0)
    (away : ∀ i, y i a ≠ 0) (transverse : ∀ i, y i (etaleParameterDerivative (k := k) b) ≠ 0)
    (independent : (Matrix.of fun l j : Option ι ↦ j.elim (x (w l)) (fun i ↦ y i (w l))).det ≠ 0) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (c : Option ι → k),
          let g := a * b ^ 2 + ∑ j, c j • w j
          let D := etaleParameterDerivative (k := k) (A := A)
          Function.Injective (Option.elim' x' y') ∧ x' g = 0 ∧
          ∀ i, y' i g = 0 ∧ y' i (D g) = 0 ∧ y' i (D (D g)) ≠ 0 := by
  obtain ⟨V,hx,hV⟩ := exists_open_parameterContact_nonzeroDirections a b w x y simple double away transverse independent
  refine ⟨V,hx,fun x' hx' ↦ ?_⟩
  obtain ⟨y',c,_,marks⟩ := hV x' hx'
  exact ⟨y',c,marks⟩

/-- An invertible evaluation matrix and transverse simple/double factors
produce a Zariski neighborhood of the simple point. Every rational point
in it is the simple zero of one section with all the indicated doubled
zeros on the actual chart. -/
theorem exists_open_parameterContact [IsAlgClosed k] [NeZero (2 : k)]
    (a b : A) (w : Option ι → A) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k)
    (simple : x a = 0) (double : ∀ i, y i b = 0)
    (away : ∀ i, y i a ≠ 0) (transverse : ∀ i, y i (etaleParameterDerivative (k := k) b) ≠ 0)
    (independent : (Matrix.of fun l j : Option ι ↦ j.elim (x (w l)) (fun i ↦ y i (w l))).det ≠ 0) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (c : Option ι → k),
          let g := a * b ^ 2 + ∑ j, c j • w j
          x' g = 0 ∧ ∀ i, y' i g = 0 ∧ y' i (etaleParameterDerivative (k := k) g) = 0 := by
  obtain ⟨V,hx,hV⟩ := exists_open_distinct_parameterContact a b w x y simple double away transverse independent
  refine ⟨V,hx,fun x' hx' ↦ ?_⟩
  obtain ⟨y',c,-,hz,hy⟩ := hV x' hx'
  exact ⟨y',c,hz,fun i ↦ ⟨(hy i).1,(hy i).2.1⟩⟩

end DimensionGrowth.CurveInterpolation
