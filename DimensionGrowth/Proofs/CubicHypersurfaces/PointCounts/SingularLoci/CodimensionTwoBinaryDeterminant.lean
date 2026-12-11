/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputLocalHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! The binary determinant in the count in singular codimension two. Three coefficient functionals on
the radical identify its vertex, while the two normal coordinates describe
the span. Their original Plücker minors occur together in one array. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Testing the symmetric square on the original axes indexed by b
multiplies every appended minor by the cube of the corresponding
two-by-two minor. The defining rows of the radical are arbitrary. -/
theorem binaryRadical_axisMinor {k : Type} [Field k] [CharZero k] {m n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (W : Matrix (Fin m) (Fin n) k)
    (B : Matrix (Fin 2) (Fin n) k) (U : Matrix (Fin 3) (Fin n) k)
    (onto : Function.Surjective W.mulVec)
    (values : ∀ a, W *ᵥ a=0 → ∀ x y : Vec k n, x ⬝ᵥ hessian F a *ᵥ y=
      (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ a) *ᵥ (B *ᵥ y))
    (b : Fin 2 → Fin n) (d : Fin m ⊕ Fin 3 → Fin n) :
    let X (i) := Pi.single (b i) (1:k)
    rowMinor (fromRows W (binaryHessianRows F X)) d=(rowMinor B b)^3*rowMinor (fromRows W U) d := by
  intro X
  let T := B.submatrix id b
  change _ = T.det^3*_
  rw [←binarySymmetricChange_det]
  apply rowMinor_restrictedRows _ onto
  intro a ker
  rw [binarySymmetricChange_apply]
  have col (i : Fin 2) : B *ᵥ X i=T.col i := mulVec_single_one B (b i)
  have row (i j : Fin 2) : (hessian F (X i) *ᵥ X j) ⬝ᵥ a =
      T.col i ⬝ᵥ binarySymmetricEntries (U *ᵥ a) *ᵥ T.col j := by
    rw [←col,←col]
    exact (dotProduct_comm ..).trans ((cubicHessian_triple_swap hom (X i) a (X j)).trans (values a ker _ _))
  ext i
  fin_cases i
  · exact row 0 0
  · exact row 0 1
  · exact row 1 1

/-- The binary determinant height identity over every fixed number field, in
the height of the original span, radical, and vertex. -/
theorem binaryRadical_determinantHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ (F : Poly K n) (A S V : Submodule K (Vec K n))
      (B : Matrix (Fin 2) (Fin n) K) (U : Matrix (Fin 3) (Fin n) K),
      F.IsHomogeneous 3 → finrank K A+5=n → Function.Surjective B.mulVec → B.mulVecLin.ker=S →
      (∀ t : Vec K 3,∃ a∈A,U *ᵥ a=t) → (∀ a,a∈V ↔ a∈A ∧ U *ᵥ a=0) →
      (∀ a∈A,∀ x y : Vec K n, x ⬝ᵥ hessian F a *ᵥ y=
        (B *ᵥ x) ⬝ᵥ binarySymmetricEntries (U *ᵥ a) *ᵥ (B *ᵥ y)) →
      planeHeight S^3*planeHeight V≤C*coeffHeight F^3*planeHeight A := by
  classical
  obtain ⟨h,hh,samples⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let M := (Nat.factorial 8:ℝ)
  have factor : 1≤M := by norm_num [M,Nat.factorial]
  let e := finrank ℚ K
  refine ⟨M^e*(h^e)^3,one_le_mul_of_one_le_of_one_le (one_le_pow₀ factor) (one_le_pow₀ (one_le_pow₀ hh)),?_⟩
  intro F A S V B U hom dim surB kerB surU kerV values
  have dims := A.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dims
  let q := (finBasisOfFinrankEq K (Vec K n ⧸ A) (show finrank K (Vec K n ⧸ A)=5 by omega)).equivFun
  let L := q.toLinearMap.comp A.mkQ
  let W := L.toMatrix'
  have ontoL : Function.Surjective L := q.surjective.comp A.mkQ_surjective
  have surW : Function.Surjective W.mulVec := by
    simpa only [W,←Matrix.coe_mulVecLin,LinearMap.mulVecLin_toMatrix'] using ontoL
  have wk (a : Vec K n) : W *ᵥ a=0 ↔ a∈A := by
    rw [L.toMatrix'_mulVec]
    change q (A.mkQ a)=0 ↔ a∈A
    rw [q.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero A
  let P := fromRows W U
  have surP : Function.Surjective P.mulVec := by
    intro t
    obtain ⟨v,hv⟩ := surW (t ∘ Sum.inl)
    obtain ⟨a,ha,eq⟩ := surU ((t ∘ Sum.inr)-U *ᵥ v)
    refine ⟨v+a,?_⟩
    rw [show P=fromRows W U from rfl,fromRows_mulVec,mulVec_add,mulVec_add,hv,(wk _).mpr ha,eq,add_zero,add_sub_cancel]
    exact funext fun j ↦ Sum.casesOn j (fun _ ↦ rfl) (fun _ ↦ rfl)
  have pk : P.mulVecLin.ker=V := by
    ext a
    change P *ᵥ a=0 ↔ a∈V
    rw [kerV,←wk,show P=fromRows W U from rfl,fromRows_mulVec]
    exact ⟨fun z ↦ ⟨funext fun i ↦ congrFun z (.inl i),funext fun i ↦ congrFun z (.inr i)⟩,
      fun ⟨w,u⟩ ↦ funext fun j ↦ Sum.casesOn j (fun i ↦ congrFun w i) (fun i ↦ congrFun u i)⟩
  have independent {ι : Type} [Fintype ι] (N : Matrix ι (Fin n) K) (sur : Function.Surjective N.mulVec) :
      LinearIndependent K N.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,N.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  obtain ⟨w,nw⟩ := some_minor_ne_zero W (independent W surW)
  obtain ⟨b,nb⟩ := some_minor_ne_zero B (independent B surB)
  obtain ⟨d,nd⟩ := some_minor_ne_zero P (independent P surP)
  have nonW : rowMinor W≠0 := fun z ↦ nw (congrFun z w)
  let T (t : Fin n × Fin n × Fin n) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  have nt : T≠0 := by
    intro zero
    have van : cubicHessianMap F=0 := (Pi.basisFun K (Fin n)).ext fun i ↦ by
      ext j l
      rw [Pi.basisFun_apply,cubicHessianMap_apply hom]
      exact congrFun zero (i,j,l)
    obtain ⟨a,ha,eq⟩ := surU ![1,0,0]
    obtain ⟨v,hv⟩ := surB ![1,0]
    have falseEq := values a ha v v
    rw [←cubicHessianMap_apply hom,van,hv,eq] at falseEq
    simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at falseEq
  obtain ⟨l,nl⟩ := Function.ne_iff.mp nt
  let _ : Nonempty (Fin n) := ⟨l.1⟩
  let z (i : (Fin 5 → Fin n) × (Fin n × Fin n × Fin n)) := rowMinor W i.1*(T^3) i.2
  let x (i : (Fin 2 → Fin n) × (Fin 5 ⊕ Fin 3 → Fin n)) := (rowMinor B^3) i.1*rowMinor P i.2
  have nz : z≠0 := fun eq ↦ mul_ne_zero nw (pow_ne_zero 3 nl) (congrFun eq (w,l))
  have loc (v : AbsoluteValue K ℝ) {c : ℝ} (one : 1≤c) (cost : IsNonarchimedean v ∨ M≤c)
      (i : (Fin 2 → Fin n) × (Fin 5 ⊕ Fin 3 → Fin n)) : v (x i)≤c*(⨆ j,v (z j)) := by
    let X (j : Fin 2) : Vec K n := Pi.single (i.1 j) 1
    let hmax := ⨆ j,v (T j)
    have rowBound (j k p) : v ((hessian F (X j) *ᵥ X k) p)≤hmax := by
      rw [show X k=Pi.single (i.1 k) 1 from rfl,mulVec_single_one]
      exact Finite.le_ciSup (fun t ↦ v (T t)) (i.1 j,p,i.1 k)
    have rows (j p) : v (binaryHessianRows F X j p)≤hmax := by
      fin_cases j
      · exact rowBound 0 0 p
      · exact rowBound 0 1 p
      · exact rowBound 1 1 p
    have minor := binaryRows_localMinor v one cost W (binaryHessianRows F X) nonW rows i.2
    have ident := binaryRadical_axisMinor hom W B U surW (fun a ker ↦ values a ((wk a).mp ker)) i.1 i.2
    change rowMinor (fromRows W (binaryHessianRows F X)) i.2=x i at ident
    rw [ident] at minor
    obtain ⟨u,hu⟩ := exists_eq_ciSup_of_finite (f:=fun u ↦ v (rowMinor W u))
    obtain ⟨t,ht⟩ := exists_eq_ciSup_of_finite (f:=fun t ↦ v (T t))
    change v (T t)=hmax at ht
    rw [←hu,←ht,mul_assoc] at minor
    exact minor.trans (mul_le_mul_of_nonneg_left
      ((show v (rowMinor W u)*v (T t)^3=v (z (u,t)) by simp [z]).le.trans
        (Finite.le_ciSup (fun j ↦ v (z j)) (u,t))) (zero_le_one.trans one))
  have glob := height_of_placeBounds x nz factor (fun v i ↦ loc v factor (Or.inr le_rfl) i)
    (fun v h i ↦ by simpa only [one_mul] using loc v le_rfl (Or.inl h) i)
  have nB : rowMinor B^3≠0 := fun eq ↦ pow_ne_zero 3 nb (congrFun eq b)
  have nP : rowMinor P≠0 := fun eq ↦ nd (congrFun eq d)
  have nT : T^3≠0 := fun eq ↦ pow_ne_zero 3 nl (congrFun eq l)
  rw [show x=_ from rfl,Height.mulHeight_fun_mul_eq nB nP,Height.mulHeight_pow,show z=_ from rfl,
    Height.mulHeight_fun_mul_eq nonW nT,Height.mulHeight_pow,NumberField.totalWeight_eq_finrank] at glob
  have tensor : Height.mulHeight T≤h^e*coeffHeight F := by
    simpa only [T,map_coordinateAxis] using samples K F hom.totalDegree_le
  have wkEq : W.mulVecLin.ker=A := Submodule.ext wk
  rw [←kerB,commonKernel_planeHeight B (independent B surB),←pk,sumRows_kernelHeight P surP,
    ←wkEq,commonKernel_planeHeight W (independent W surW)]
  refine glob.trans ?_
  calc M^e*(Height.mulHeight (rowMinor W)*Height.mulHeight T^3) ≤
      M^e*(Height.mulHeight (rowMinor W)*(h^e*coeffHeight F)^3) := by gcongr
    _ = _ := by ring

end DimensionGrowth
