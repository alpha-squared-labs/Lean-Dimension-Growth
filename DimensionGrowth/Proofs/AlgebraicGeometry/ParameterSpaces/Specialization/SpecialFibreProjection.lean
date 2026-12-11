/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.SpaceCurveProjection
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.PrimePrimitiveCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! A bounded-degree equation containing the centres on the special
fibre of the flat closure. An auxiliary projection from the chart
X₃=0 restricts to an isomorphism on the plane X₀=0. A primitive model
of its degree-e image equation therefore stays nonzero on that plane
at every prescribed prime, including in the presence of vertical
components at infinity. -/

public noncomputable section
open MvPolynomial NumberField Matrix
open scoped Classical
namespace DimensionGrowth

/-- Choose a global equation with at least one coefficient a unit locally. -/
theorem primePrimitiveMvPolynomial {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (nz : F ≠ 0)
    (P : Ideal (Integers K)) [P.IsPrime] (nP : P ≠ ⊥) :
    ∃ (H : Poly (Integers K) n) (a : K), a ≠ 0 ∧ MvPolynomial.map (algebraMap (Integers K) K) H = C a*F ∧
      ∃ t, H.coeff t ∉ P := by
  let x (i : F.support) := F.coeff i.val
  obtain ⟨t,ht⟩ := support_nonempty.mpr nz
  have nx : x ≠ 0 := fun h ↦ (mem_support_iff.mp ht) (congrFun h ⟨t,ht⟩)
  obtain ⟨z,a,na,scale,i,unit⟩ := primePrimitiveTuple x nx P nP
  obtain ⟨H,model⟩ : C a*F ∈ Set.range (MvPolynomial.map (algebraMap (Integers K) K)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro b hb
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hb
    rw [coeff_C_mul]
    by_cases hm : m ∈ F.support
    · exact ⟨_,scale ⟨m,hm⟩⟩
    · exact ⟨0,by simp [notMem_support_iff.mp hm]⟩
  refine ⟨H,a,na,model,i.val,?_⟩
  have eq := congrArg (fun f : Poly K n ↦ f.coeff i.val) model
  rw [coeff_map,coeff_C_mul] at eq
  exact (RingOfIntegers.coe_injective (eq.trans (scale i).symm)) ▸ unit

/-- Scale a homogeneous equation into the global integer ring with a
unit coefficient at a prescribed prime, keeping its degree. -/
theorem primePrimitiveForm {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous e) (nz : F ≠ 0)
    (P : Ideal (Integers K)) [P.IsPrime] (nP : P ≠ ⊥) :
    ∃ (H : Poly (Integers K) n) (a : K), a ≠ 0 ∧ MvPolynomial.map (algebraMap (Integers K) K) H = C a*F ∧
      H.IsHomogeneous e ∧ ∃ t, H.coeff t ∉ P := by
  obtain ⟨H,a,na,model,unit⟩ := primePrimitiveMvPolynomial F nz P nP
  exact ⟨H,a,na,model,IsHomogeneous.of_map (RingOfIntegers.coe_injective (K := K)) (model ▸ hom.C_mul a),unit⟩

private def integerProjectionPullback {R : Type*} [CommRing R] {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : Poly R m →ₐ[R] Poly R n :=
  aeval fun i ↦ ∑ j, C (A i j:R)*X j

private theorem pullback_map {R S : Type*} [CommRing R] [CommRing S] {n m : ℕ}
    (φ : R →+* S) (A : Matrix (Fin m) (Fin n) ℤ) (H : Poly R m) :
    MvPolynomial.map φ (integerProjectionPullback A H) = integerProjectionPullback A (MvPolynomial.map φ H) := by
  have eq := map_aeval_eq_aeval_map φ (MvPolynomial.map (σ := Fin n) φ) (by ext; simp) H
    (fun i ↦ ∑ j, C (A i j:R)*X j)
  simpa [integerProjectionPullback,Function.comp_def] using eq

private theorem pullback_eval {k : Type*} [Field k] {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (z : Vec k n) (H : Poly k m) :
    eval z (integerProjectionPullback A H) = eval (intMap A z) H := by
  induction H using MvPolynomial.induction_on with
  | C _ => simp [integerProjectionPullback]
  | add _ _ h g => simp only [map_add,h,g]
  | mul_X _ i h =>
    simp only [map_mul,h]
    congr 1
    simp [integerProjectionPullback,intMap]

/-- An integral multiple of an equation of the generic image vanishes
on the projected special fibre of the actual contracted homogeneous ideal. -/
theorem specialFibre_projectionRelation {K k : Type} [Field K] [NumberField K] [Field k]
    (I : Ideal (Poly K 4)) (red : Integers K →+* k) (A : Matrix (Fin 3) (Fin 4) ℤ)
    (H : Poly (Integers K) 3) (relation : MvPolynomial.map (algebraMap (Integers K) K) H ∈
      RingHom.ker (projectionMap I A)) {z : Vec (Alg k) 4}
    (hz : z ∈ zeroLocus (Alg k) (integralClosureEquations I red)) :
    eval (intMap A z) (geometric (MvPolynomial.map red H)) = 0 := by
  have mem : MvPolynomial.map (algebraMap (Integers K) K) (integerProjectionPullback A H) ∈ I := by
    rw [pullback_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mp relation
  have van := hz _ (Ideal.mem_map_of_mem (MvPolynomial.map red) mem)
  rw [aeval_def,← eval_map,pullback_map,pullback_map,pullback_eval] at van
  exact van

/-- The special support on the centre chart is contained in a nonzero
plane equation of degree at most e. The curve may have bad reduction.
The equation is valid on the full geometric zero locus of the reduction. -/
theorem specialBoundary_gridEquation {K k : Type} [Field K] [NumberField K] [Field k]
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) {e : ℕ}
    (degree : DimDegree I 1 e) (pos : 0 < e) (red : Integers K →+* k) (np : RingHom.ker red ≠ ⊥) :
    ∃ f : Poly (Alg k) 2, f ≠ 0 ∧ f.totalDegree ≤ e ∧ ∀ i j : Alg k,
      ![0,i,j,1] ∈ zeroLocus (Alg k) (integralClosureEquations I red) → eval ![i,j] f = 0 := by
  by_cases atZero : X 3 ∈ I
  · refine ⟨1,one_ne_zero,by simp,fun i j hz ↦ ?_⟩
    have mem : X 3 ∈ integralClosureEquations I red := by
      have h : X 3 ∈ I.comap (MvPolynomial.map (algebraMap (Integers K) K)) := by
        change MvPolynomial.map _ (X 3) ∈ I
        simpa using atZero
      simpa [integralClosureEquations] using Ideal.mem_map_of_mem (MvPolynomial.map red) h
    exact False.elim ((one_ne_zero : (1:Alg k) ≠ 0) (by simpa using hz _ mem))
  let σ := Equiv.swap (0 : Fin 4) 3
  let T : Finset ℤ := (Finset.range (e+1)).map Nat.castEmbedding
  have side : T.card = e+1 := by simp [T]
  obtain ⟨bad,bound,good⟩ := spaceCurve_birationalExceptions I hi geom degree pos σ
    (by simpa [σ] using atZero) T
  have more : bad.card < (T ×ˢ T).card := by
    rw [Finset.card_product]
    exact bound.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  obtain ⟨u,hu,keep⟩ := Finset.not_subset.mp (fun h ↦ more.not_ge (Finset.card_le_card h))
  let A := chartCentreMatrix σ u
  obtain ⟨_,G,kerG,hG,_⟩ := good u hu keep
  let : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  obtain ⟨H,a,_,model,hom,t,unit⟩ := primePrimitiveForm G hG.1 hG.irreducible.ne_zero (RingHom.ker red) np
  let F := geometric (MvPolynomial.map red H)
  have nz : F ≠ 0 := by
    apply (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k (Alg k)).injective)).mpr
    intro z
    apply unit
    rw [RingHom.mem_ker,← coeff_map,z]
    simp
  have hF : F.IsHomogeneous e := (hom.map red).map _
  have chart := homogenized_firstChart hF
  have relation : MvPolynomial.map (algebraMap (Integers K) K) H ∈ RingHom.ker (projectionMap I A) := by
    rw [model,kerG]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨firstChart 1 F,fun h ↦ nz (by simpa [h,homogenized] using chart.2.symm),chart.1,fun i j hz ↦ ?_⟩
  have image := specialFibre_projectionRelation I red A H relation hz
  have eq : intMap A (![0,i,j,1] : Vec (Alg k) 4) = Fin.cons 1 ![i,j] := by
    rw [show A = _ from rfl,chartCentreMatrix_apply,boundaryCentreMatrix_apply]
    funext l
    fin_cases l <;> simp [σ,Equiv.swap_apply_def]
  rw [firstChart_eval]
  exact eq ▸ image

/-- Finiteness on the *special* fibre holds outside at most e times
the grid side many centres. No smoothness or good reduction of the
space curve is used. -/
theorem specialFibre_projectionExceptions {K k : Type} [Field K] [NumberField K] [Field k]
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) {e : ℕ}
    (degree : DimDegree I 1 e) (pos : 0 < e) (red : Integers K →+* k) (sur : Function.Surjective red)
    (np : RingHom.ker red ≠ ⊥) (T : Finset ℤ)
    (distinct : Set.InjOn (fun i : ℤ ↦ (i:Alg k)) T) :
    ∃ bad : Finset (ℤ × ℤ), bad.card ≤ e*T.card ∧ ∀ u ∈ T ×ˢ T, u ∉ bad →
      let J := integralClosureEquations I red
      let A := boundaryCentreMatrix u
      Module.Finite (projectionAlgebra J (projectionForms A)) (Poly k 4 ⧸ J) := by
  let E := Alg k
  obtain ⟨f,nf,df,cut⟩ := specialBoundary_gridEquation I hi geom degree pos red np
  let coords (u : ℤ × ℤ) : Vec E 2 := ![(u.1:E),(u.2:E)]
  let bad := (T ×ˢ T).filter (fun u ↦ eval (coords u) f = 0)
  let S := T.image (fun i : ℤ ↦ (i:E))
  have size : S.card = T.card := Finset.card_image_of_injOn distinct
  let Z := (Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter (fun z ↦ eval z f = 0)
  have cost : bad.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn coords
    · intro u hu
      obtain ⟨h,van⟩ := Finset.mem_filter.mp hu
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ ?_),van⟩
      fin_cases i
      · exact Finset.mem_image_of_mem _ h₁
      · exact Finset.mem_image_of_mem _ h₂
    · intro u hu v hv h
      obtain ⟨u₁,u₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
      obtain ⟨v₁,v₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
      exact Prod.ext (distinct u₁ v₁ (congrFun h 0)) (distinct u₂ v₂ (congrFun h 1))
  have bound : bad.card ≤ e*T.card := by
    rcases T.eq_empty_or_nonempty with he | ne
    · simp [bad,he]
    have side : 0 < (S.card:ℚ≥0) := by exact_mod_cast size ▸ ne.card_pos
    have cross := (div_le_div_iff₀ (pow_pos side 2) side).mp (schwartz_zippel_totalDegree nf S)
    rw [pow_two,← mul_assoc] at cross
    have count : Z.card ≤ f.totalDegree*S.card := by exact_mod_cast le_of_mul_le_mul_right cross side
    exact cost.trans (count.trans (Nat.mul_le_mul df size.le))
  refine ⟨bad,bound,fun u hu keep ↦ ?_⟩
  let J := integralClosureEquations I red
  have hom : ∀ g ∈ J, ∀ t, homogeneousComponent t g ∈ J := by
    intro g hg t
    obtain ⟨p,hp,rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective red sur)).mp hg
    rw [← boundary_map_homogeneousComponent]
    apply Ideal.mem_map_of_mem
    change MvPolynomial.map _ (homogeneousComponent t p) ∈ I
    rw [boundary_map_homogeneousComponent]; exact hi.1 _ hp t
  apply finite_of_projectionCentre (E := E) J hom _ (projectionForms_hom _)
  intro z hz vanish
  have zero : intMap (boundaryCentreMatrix u) z = 0 :=
    funext fun i ↦ (aeval_projectionForms _ z i (K := k)).symm.trans (vanish i)
  rw [boundaryCentreMatrix_apply] at zero
  have z0 : z 0 = 0 := congrFun zero 0
  have z1 : z 1 = (u.1:E)*z 3 := sub_eq_zero.mp (congrFun zero 1)
  have z2 : z 2 = (u.2:E)*z 3 := sub_eq_zero.mp (congrFun zero 2)
  by_cases z3 : z 3 = 0
  · funext i
    fin_cases i <;> simp_all
  have eq : (z 3)⁻¹ • z = ![0,(u.1:E),(u.2:E),1] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,z0,z1,z2,z3,mul_left_comm]
  exact False.elim (keep (Finset.mem_filter.mpr ⟨hu,cut _ _
    (eq ▸ boundarySpecialCone I hi red (z 3)⁻¹ z hz)⟩))

end DimensionGrowth
