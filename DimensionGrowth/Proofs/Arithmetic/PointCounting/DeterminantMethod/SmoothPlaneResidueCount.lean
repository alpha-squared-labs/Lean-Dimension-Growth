/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecifiedJetCovers
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveBoxModel
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveDeterminant
import Mathlib.Data.Nat.Choose.Cast

/-! Count the points of a varying plane conic or cubic in one smooth
residue class, before changing the original affine coordinates. The model
primitive at the residue prime and the bounded model used at the other
places can differ by any nonzero scalar of the number field. -/

public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- At the plane Hilbert rank each original maximal minor receives the
full single-class gain. The term of order t accommodates both degrees. -/
theorem smoothLowCurve_minorIdeal {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    (red : R →+* k) (sur : Function.Surjective red) (prime : RingHom.ker red ≠ ⊥)
    {e t : ℕ} (deg : e = 2 ∨ e = 3) (ht : 4 ≤ t)
    (q : Poly R 2) (x : Fin ((t+2).choose 2-(t-e+2).choose 2) → Vec R 2)
    (ctx : jetContext red q x) :
    monomialIdeal x t ≤ (RingHom.ker red)^⌊(e:ℝ)^2/2*t^2-2*t⌋₊ := by
  let m := (t+2).choose 2-(t-e+2).choose 2
  have rank := curveHilbertRank (e := e) (t := t) (by omega) (by omega) (by omega)
  have size : e*t ≤ m := by
    dsimp only [m]; rw [rank]; rcases deg with rfl | rfl <;> omega
  have gain : ⌊(e:ℝ)^2/2*t^2-2*t⌋₊ ≤ m.choose 2 := by
    apply le_trans _ (Nat.choose_le_choose 2 size)
    apply Nat.floor_le_of_le
    rw [Nat.cast_choose_two, Nat.cast_mul]
    rcases deg with rfl | rfl <;> push_cast <;> nlinarith [Nat.cast_nonneg t (α := ℝ)]
  apply Ideal.span_le.mpr
  rintro _ ⟨a,_,rfl⟩
  let p (j : Fin m) : Poly R 2 := ∏ i, X i ^ a j i
  have det := smoothAffinePlaneCurve_det red sur prime ctx p
  apply (Ideal.pow_le_pow_right gain)
  simpa only [p,map_prod,map_pow,eval_X,monomialMinor] using det

/-- The relative width T and the norm of the specified prime are at
most B^A. There is no bound on the coefficients of the supplied equation.
Smoothness is required only at the counted residue. -/
theorem smoothPlaneResidue_count (other : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    {e : ℕ} (deg : e = 2 ∨ e = 3) (A η : ℝ) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ T : ℝ, 1 ≤ T → T ≤ B^A → ∀ q : Poly (𝓞 K) 2, q.totalDegree = e →
    Irreducible (geometric (map (algebraMap (𝓞 K) K) q)) →
    ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
    ∀ r : Vec k 2, (∃ j, eval r (pderiv j (map red q)) ≠ 0) →
    let P := ((RingHom.ker red).absNorm:ℝ)
    P ≤ B^A → CardBound {x : Vec (𝓞 K) 2 | eval x q = 0 ∧ red ∘ x = r ∧
        ∀ i, integralWidth (x i:K) T} (20*B^η*max 1 (T^(1/(e:ℝ))/P)) := by
  obtain ⟨E,hE,models⟩ := planeCurve_boxModel K e A
  let γ := (e:ℝ)^2/2
  have ep : 0 < (e:ℝ) := by rcases deg with rfl | rfl <;> norm_num
  have γp : 0 < γ := by dsimp only [γ]; positivity
  filter_upwards [eventually_ge_atTop (2:ℝ), jetCoveringDegree other K (r := 2) (e := e)
    (Or.inr ⟨rfl,by omega,by omega⟩) E η γ 2 ((le_max_left ..).trans hE) hη γp.le (by norm_num)]
    with B big cover
  intro T one cap q dq irr k _ _ red sur r smooth P pcap
  let φ := algebraMap (𝓞 K) K
  let f := map φ q
  let S := {x : Vec (𝓞 K) 2 | eval x q = 0 ∧ red ∘ x = r ∧ ∀ i, integralWidth (x i:K) T}
  let coords (x : Vec (𝓞 K) 2) := φ ∘ x
  have inj : Function.Injective coords := fun x y h ↦ funext fun i ↦ RingOfIntegers.coe_injective (congrFun h i)
  have values (x : Vec (𝓞 K) 2) (hx : x ∈ S) : coords x ∈ zeroBox f T :=
    ⟨⟨fun i ↦ (hx.2.2 i).1,fun i ↦ (hx.2.2 i).2⟩,(map_eval φ x q).symm.trans (by rw [hx.1,map_zero])⟩
  have fin := Set.Finite.of_injOn values inj.injOn (zeroBox_finite f T one)
  have df : f.totalDegree = e := by simpa only [f,φ,totalDegree,support_map_of_injective q RingOfIntegers.coe_injective] using dq
  have hB : 1 ≤ B := by linarith
  have be := Real.rpow_le_rpow_of_exponent_le hB ((le_max_right 1 A).trans hE)
  let W := max 1 (T^(1/(e:ℝ))/P)
  have scale : 1 ≤ B^η*W := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hB hη.le) (le_max_left ..)
  rcases models B T big one cap f df irr with small | ⟨a,g,na,model,size⟩
  · refine ⟨fin,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ values inj.injOn small.1)).trans (small.2.trans ?_)⟩
    change (e:ℝ)^2 ≤ 20*B^η*W
    rcases deg with rfl | rfl <;> norm_num <;> linarith only [scale]
  let f' := map φ g
  have nf : f ≠ 0 := fun z ↦ by simp [z] at df; omega
  have df' : f'.totalDegree = e := by
    change (map φ g).totalDegree = e
    rw [model,totalDegree_mul_of_isDomain (C_ne_zero.mpr na) nf,totalDegree_C,zero_add,df]
  have dg : g.totalDegree = e := by simpa only [f',φ,totalDegree,support_map_of_injective g RingOfIntegers.coe_injective] using df'
  have irreducible : Irreducible (geometric f') := by
    have id : geometric f' = C (algebraMap K (Alg K) a)*geometric f := by simp [f',model,geometric,φ]
    exact id ▸ (irreducible_isUnit_mul (((map_ne_zero _).mpr na).isUnit.map C)).mpr irr
  obtain ⟨j,unit⟩ := smooth
  let x (i : S) := i.val
  have rows (i : S) : eval (x i) g = 0 ∧ (∃ d, eval (x i) (pderiv d g) ≠ 0) ∧ coords (x i) ∈ integralBox K 2 T := by
    have hx := values (x i) i.property
    refine ⟨RingOfIntegers.coe_injective ?_,⟨j,?_⟩,hx.1⟩
    · rw [map_eval,model,map_mul,eval_C,hx.2,mul_zero,map_zero]
    · intro zero
      have z := congrArg φ zero
      rw [map_eval,← pderiv_map,model,pderiv_C_mul,map_mul,eval_C,map_zero] at z
      have d := (mul_eq_zero.mp z).resolve_left na
      change eval (φ ∘ x i) (pderiv j (map φ q)) = 0 at d
      rw [pderiv_map,← map_eval] at d
      have orig := (map_eq_zero_iff φ (show Function.Injective φ from RingOfIntegers.coe_injective)).mp d
      have localZero := congrArg red orig
      rw [map_eval,← pderiv_map,i.property.2.1,map_zero] at localZero
      exact unit localZero
  let _ := fin.to_subtype
  let p := RingHom.ker red
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  obtain ⟨G,proper,on,degree⟩ := cover g T p one (cap.trans be) (NeZero.ne p) inferInstance (pcap.trans be)
    dg irreducible (model ▸ size) x rows (by
      intro t ht u
      have ctx : jetContext red q (x ∘ u) :=
        ⟨fun i ↦ (u i).property.1,r,fun i d ↦ congrFun (u i).property.2.1 d,j,unit⟩
      simpa only [Nat.reduceSub,pow_one,γ] using smoothLowCurve_minorIdeal red sur (NeZero.ne p) deg ht q _ ctx)
  have noDiv : ¬ f ∣ G := by
    intro dv
    apply proper
    apply map_dvd (MvPolynomial.map (algebraMap K (Alg K)))
    change map φ g ∣ G
    rw [model]
    exact ((associated_unit_mul_left _ _ (na.isUnit.map C)).dvd_iff_dvd_left).mpr dv
  let Z := (coords '' S).toFinite.toFinset
  have inter := affinePlaneIntersection_card f G (irreducible_of_geometric irr) noDiv Z (by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := (coords '' S).toFinite.mem_toFinset.mp hz
    exact ⟨(values u hu).2,on ⟨u,hu⟩⟩)
  have card : S.ncard ≤ e*G.totalDegree := by
    rw [df] at inter
    calc
      _ = (coords '' S).ncard := (Set.ncard_image_of_injective _ inj).symm
      _ = Z.card := Set.ncard_eq_toFinset_card ..
      _ ≤ _ := inter
  have nonzero : g ≠ 0 := fun z ↦ by simp [z] at dg; omega
  have m1 := (weightedHeight_of_boundedCoefficients g nonzero one (Real.one_le_rpow hB (zero_le_one.trans ((le_max_left ..).trans hE)))
    (model ▸ size)).1
  have discount := Real.rpow_le_one_of_one_le_of_nonpos m1 (show -(1/(e:ℝ)^2) ≤ 0 from neg_nonpos.mpr (by positivity))
  have pp : 0 < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (NeZero.ne p)))
  simp only [show (2:ℕ) ≠ 3 by decide,ite_false,show (e:ℝ)/2/(e^2/2) = 1/e by field_simp,
    show -(1/2:ℝ)/((e:ℝ)^2/2) = -(1/e^2) by field_simp,show -γ/((e:ℝ)^2/2) = -1 by dsimp only [γ]; field_simp,
    Real.rpow_neg_one] at degree
  have mx : max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-(1/(e:ℝ)^2))*P⁻¹) ≤ W := by
    apply max_le_max_left
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) discount) (inv_nonneg.mpr pp.le)
  have bd := degree.trans (mul_le_mul_of_nonneg_left mx (by positivity))
  refine ⟨fin,(Nat.cast_le.mpr card).trans ?_⟩
  rw [Nat.cast_mul]
  have e4 : (e:ℝ) ≤ 4 := by rcases deg with rfl | rfl <;> norm_num
  apply (mul_le_mul e4 bd (Nat.cast_nonneg _) (by norm_num)).trans_eq
  ring

end DimensionGrowth
