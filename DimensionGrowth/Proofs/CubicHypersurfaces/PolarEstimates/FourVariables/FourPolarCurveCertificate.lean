/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveSums
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata

/-! Uniform translation and frequency masks for a ternary curve with no
geometric line. The exceptional translations form the positive-dimensional
fibre locus of a single incidence, including for reducible curves. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem curveOverlap_stable {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈S ↔ x∈S) :
    let T := {z : Vec (Alg k) n | (S ∩ {x | x-z∈S}).Infinite}
    ∀ (σ : Alg k ≃ₐ[k] Alg k) z,extendVec σ.toRingHom z∈T ↔ z∈T := by
  intro T
  have forward (σ : Alg k ≃ₐ[k] Alg k) (z : Vec (Alg k) n) (hz : z∈T) : extendVec σ.toRingHom z∈T := by
    let f := extendVec (n:=n) σ.toRingHom
    have inj : Function.Injective f := fun _ _ eq ↦ funext fun i ↦ σ.injective (congrFun eq i)
    have maps : Set.MapsTo f (S ∩ {x | x-z∈S}) (S ∩ {x | x-f z∈S}) := by
      intro x hx
      have sub : f (x-z)=f x-f z := funext fun i ↦ σ.map_sub _ _
      exact ⟨(stable σ x).mpr hx.1,show f x-f z∈S from sub ▸ (stable σ (x-z)).mpr hx.2⟩
    exact fun small ↦ hz (small.of_injOn maps inj.injOn)
  intro σ z
  constructor
  · intro hz
    have eq : extendVec σ.symm.toRingHom (extendVec σ.toRingHom z)=z := funext fun i ↦ σ.symm_apply_apply _
    exact eq ▸ forward σ.symm _ hz
  · exact forward σ z

/-- Once the infinite geometric translation fibres form a finite set,
its rational points and the entire remaining pair domain have bounds
depending only on the original complexity. -/
theorem fourPolar_curveTranslationCertificate (b : ℕ) :
    ∃ d t : ℕ, ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) 3)),
      complexity S b → (∀ (σ : Alg k ≃ₐ[k] Alg k) x,extendVec σ.toRingHom x∈S ↔ x∈S) →
      affineDim S=1 → {z : Vec (Alg k) 3 | (S ∩ {x | x-z∈S}).Infinite}.Finite →
      fourPolarCurveSlice S b d t := by
  let a := 6+b
  let u := a+a+a*a
  obtain ⟨e,strata⟩ := largeFibreLocus_complexity 3 3 u 0
  obtain ⟨c,compl⟩ := constructibleComplement_bound 3 e
  obtain ⟨v,count⟩ := finiteFieldConstructible_count e 3
  refine ⟨u+(6+c)+u*(6+c),⌈v⌉₊,?_⟩
  intro k _ _ S cs stable dim finite
  let H : Vec (Alg k) 6 →ₗ[Alg k] Vec (Alg k) 3 := LinearMap.funLeft _ _ (Fin.castAdd 3)
  let L : Vec (Alg k) 6 →ₗ[Alg k] Vec (Alg k) 3 := LinearMap.funLeft _ _ (Fin.natAdd 3)
  let Z := L ⁻¹' S ∩ (L-H) ⁻¹' S
  let T := {z : Vec (Alg k) 3 | (S ∩ {x | x-z∈S}).Infinite}
  have cz : complexity Z u := (complexity_linearPullback L cs).inter (complexity_linearPullback (L-H) cs)
  have fibre (z : Vec (Alg k) 3) : {x : Vec (Alg k) 3 | Fin.append z x∈Z}=S ∩ {x | x-z∈S} := by
    have frontEq (x : Vec (Alg k) 3) : H (Fin.append z x)=z := funext fun i ↦ Fin.append_left ..
    have backEq (x : Vec (Alg k) 3) : L (Fin.append z x)=x := funext fun i ↦ Fin.append_right ..
    ext x
    change (L (Fin.append z x)∈S ∧ L (Fin.append z x)-H (Fin.append z x)∈S) ↔ _
    rw [frontEq,backEq]
    rfl
  have eq : largeFibreLocus (m:=3) (n:=3) Z 0=T := by
    ext z
    change (¬dimAtMost {x : Vec (Alg k) 3 | Fin.append z x∈Z} 0) ↔ _
    rw [fibre]
    exact not_congr ⟨fourPolar_finite_of_dimZero _,dimAtMost_zero_of_finite⟩
  have ct : complexity T e := eq ▸ strata (Alg k) Z cz
  have cp := ((complexity_linearPullback H cs).inter (complexity_linearPullback L cs)).inter
    (complexity_linearPullback (H-L) (compl (Alg k) T ct))
  have pairs : fourPolarCurvePairs S T=(H ⁻¹' S ∩ L ⁻¹' S) ∩ (H-L) ⁻¹' Tᶜ :=
    Set.ext (fun _ ↦ and_assoc.symm)
  have num := (count k T 0 ct (dimAtMost_zero_of_finite finite)).2
  rw [pow_zero,mul_one] at num
  exact ⟨cs,stable,dim,T,pairs ▸ cp,curveOverlap_stable S stable,fun z outside ↦ not_not.mp outside,
    Nat.cast_le.mp (num.trans (Nat.le_ceil v))⟩

/-- The two original equations and exclusion of geometric affine lines suffice
for the ternary character-sum certificate uniformly in the residue field. -/
theorem fourPolar_curveCertificate_of_noLine :
    ∃ d t : ℕ, ∀ (k : Type) [Field k] [Fintype k], 3<ringChar k → ∀ (q f : Poly k 3),
      q.totalDegree≤2 → f.totalDegree≤3 →
      let S := {x : Vec (Alg k) 3 | eval x (geometric q)=0 ∧ eval x (geometric f)=0}
      affineDim S=1 → (∀ x v : Vec (Alg k) 3,v≠0 → ¬∀ t : Alg k,x+t • v∈S) →
      fourPolarCurveSlice S 7 d t := by
  obtain ⟨d,t,certificate⟩ := fourPolar_curveTranslationCertificate 7
  refine ⟨d,t,?_⟩
  intro k _ _ large q f dq df S dim noLine
  let U : Chart (Alg k) 3 := ⟨[geometric q,geometric f],[]⟩
  have degree (g : Poly k 3) : (geometric g).totalDegree=g.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have bounded : U.bounded 3 := by
    refine ⟨by simp [U],?_⟩
    intro P hP
    simp only [U,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at hP
    rcases hP with rfl|rfl
    · exact (degree q).le.trans (dq.trans (by decide))
    · exact (degree f).le.trans df
  have cs : S=U.carrier := by ext x;simp [U,Chart.carrier,S]
  have fixed (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) 3) (g : Poly k 3) :
      eval (extendVec σ.toRingHom x) (geometric g)=σ (eval x (geometric g)) := by
    have eq : map σ.toRingHom (geometric g)=geometric g := by
      change map _ (map _ _) = _
      rw [MvPolynomial.map_map]
      exact congrArg (fun φ : k →+* Alg k ↦ map φ g) (RingHom.ext σ.commutes)
    have value := (MvPolynomial.map_eval σ.toRingHom x (geometric g)).symm
    rw [eq] at value
    exact value
  have closed : algebraicSet S := by
    apply Set.Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
    intro x hx
    exact ⟨hx _ (fun _ hy ↦ hy.1),hx _ (fun _ hy ↦ hy.2)⟩
  let forms : Fin 2 → Poly (Alg k) 3 := ![geometric q,geometric f]
  have stable (σ : Alg k ≃ₐ[k] Alg k) (x) : extendVec σ.toRingHom x∈S ↔ x∈S := by
    change (eval (extendVec σ.toRingHom x) (geometric q)=0 ∧ eval (extendVec σ.toRingHom x) (geometric f)=0) ↔ _
    rw [fixed,fixed]
    exact and_congr σ.map_eq_zero_iff σ.map_eq_zero_iff
  apply certificate k S (cs ▸ Chart.complexity_carrier bounded) stable dim
  apply fourPolar_curveInfiniteTranslations_finite (d:=3) forms _ (large.trans_eq (Algebra.ringChar_eq k (Alg k)))
    S closed dim.le
  · intro x hx i
    fin_cases i
    · exact hx.1
    · exact hx.2
  · intro x v nv all
    exact noLine x v nv (fun t ↦ ⟨all t 0,all t 1⟩)
  · intro i
    fin_cases i
    · exact (degree q).le.trans (dq.trans (by decide))
    · exact (degree f).le.trans df

end DimensionGrowth
