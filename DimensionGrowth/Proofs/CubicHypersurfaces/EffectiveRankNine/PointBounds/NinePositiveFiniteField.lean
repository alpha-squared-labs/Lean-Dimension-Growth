/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveLocalExclusions
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryOutputSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The original rank-nine number-field estimate now depends only on
finite-field nonopposite rows satisfying the geometric exclusions. -/

@[expose] public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The norm-bounded element keeps the saturated reduction of the
original hyperplane, as well as the binary output incidence on it.
This includes residue models with no binary output in characteristic
zero and does not require any field of definition for its quotient. -/
theorem positiveFlag_oneOutputCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ d : ℝ,∀ B≥(2:ℝ),∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      PositiveFlagBox F H 9 B A →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      ∃ t : 𝓞 K,t≠0 ∧ ((Ideal.span {t}).absNorm:ℝ)≤B^d ∧ ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ t≠0 →
        let r := (algebraMap k (Alg k)).comp ρ
        (hasOneBinaryOutput (geometric (MvPolynomial.map ρ F)) (integralPlaneReduction H r) ↔
          hasOneBinaryOutput (geometric f) (baseSpace H)) := by
  obtain ⟨t,ht,normal⟩ := hyperplane_integralNormal K n A
  obtain ⟨u,_,coeffCap⟩ := constant_times_power_bound A (19/25)
  let w := max u t
  have wt : t≤w := le_max_right ..
  obtain ⟨e,certificate⟩ := oneBinaryOutput_reductionCertificate K n
  refine ⟨w*e+t,?_⟩
  intro B big F H data f
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : 2≤B^w := big.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo (ht.trans wt))
  obtain ⟨a,i,ni,ker,narrow,pivotNorm⟩ := normal B big H data.invariant.1 ((le_max_left ..).trans data.heights)
  have coeffBound (d) (hd : d∈F.support) : integralWidth (F.coeff d:K) (B^w) := by
    have mem : d∈f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hd
    have bound : integralWidth (F.coeff d:K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using data.coeff d mem
    exact ⟨bound.1,fun v ↦ (bound.2 v).trans ((coeffCap B big).trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..)))⟩
  have normalBound (j) : integralWidth (a j:K) (B^w) := ⟨(narrow j).1,fun v ↦
    ((narrow j).2 v).trans (Real.rpow_le_rpow_of_exponent_le bo wt)⟩
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  have na : (fun j ↦ (a j:K))≠0 := fun h ↦ ni (RingOfIntegers.coe_injective (congrFun h i))
  have original : baseSpace H=(dotProductEquiv (Alg K) (Fin n) (g ∘ a)).ker := ker ▸ normalKernel_baseChange na
  have mapped : geometric f=MvPolynomial.map g F := MvPolynomial.map_map ..
  have intHom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective data.geo.1
  obtain ⟨z,nz,sz,retain⟩ := certificate F a (B^w) scale intHom.totalDegree_le coeffBound normalBound
  refine ⟨z*a i,mul_ne_zero nz ni,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul sz pivotNorm (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg bp.le _) _)
  · intro k _ ρ kept r
    rw [map_mul] at kept
    obtain ⟨good,pi⟩ := mul_ne_zero_iff.mp kept
    have pr : r (a i)≠0 := fun zero ↦ pi ((algebraMap k (Alg k)).injective (zero.trans (map_zero _).symm))
    rw [integralHyperplane_reductionSpan a i ker r pr,original,mapped,geometric,MvPolynomial.map_map]
    exact retain k ρ good

/-- Away from one polynomially bounded element, the original residual
family remains outside the maximal-linear-space case and cannot have
both a rank-nine Hessian and a nonsingular binary output on its
prescribed geometric hyperplane. -/
theorem ninePositive_residueExclusions (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) (A : ℝ) :
    ∃ d : ℝ,∀ B≥(2:ℝ),∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      PositiveFlagBox F H 9 B A → ¬ninePositiveGlobalCase (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      ∃ t : 𝓞 K,t≠0 ∧ ((Ideal.span {t}).absNorm:ℝ)≤B^d ∧ ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ t≠0 →
        let g := geometric (MvPolynomial.map ρ F)
        let r := (algebraMap k (Alg k)).comp ρ
        ¬hasSingularLinearSpace g (n-4) ∧ ((∀ y : Vec (Alg k) n,(hessian g y).rank<9) ∨
          ¬hasOneBinaryOutput g (integralPlaneReduction H r)) := by
  obtain ⟨d,keep⟩ := ninePositive_localGeometryCertificate K n hn A
  obtain ⟨e,forms⟩ := positiveFlag_oneOutputCertificate K n A
  refine ⟨d+e,?_⟩
  intro B big F H data outside
  let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
  obtain ⟨s,ns,hs,select⟩ := keep B big F H data outside
  obtain ⟨t,nt,ht,table⟩ := forms B big F H data
  refine ⟨s*t,mul_ne_zero ns nt,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add (by linarith : 0<B)]
    exact mul_le_mul hs ht (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  · intro k _ ρ kept g r
    obtain ⟨ss,st⟩ := mul_ne_zero_iff.mp (map_mul ρ s t ▸ kept)
    obtain ⟨none,defect⟩ := select k ρ
    refine ⟨none ss,?_⟩
    by_cases ranks : ∃ x : Vec (Alg K) n,9≤(hessian (geometric f) x).rank
    · right
      rintro output
      obtain ⟨E,S,flag,dim⟩ := (table k ρ st).mp output
      exact outside (Or.inr ⟨ranks,H,E,S,flag,dim⟩)
    · exact Or.inl (defect (fun x ↦ lt_of_not_ge (fun h ↦ ranks ⟨x,h⟩)))

/-- The nonopposite rows restricted to the two original ambients and
the remaining residual geometry. This is a purely finite-field input.
The singular span and maximal components need only be geometric. -/
def ninePositiveRowsIn (n : ℕ) : Prop :=
    ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (H : Submodule k (Vec k n))
      (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
      positiveBinaryFlag (geometric F) (baseSpace H) →
      (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
      ¬hasSingularLinearSpace (geometric F) (n-4) →
      ((∀ y : Vec (Alg k) n,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
      ∃ O : Set (Vec (Alg k) n),admissibleOpen (baseSpace H) O b ∧
        fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

/-- The two remaining original ambient dimensions. -/
def ninePositiveFiniteFieldRows : Prop := ∀ n : ℕ,10≤n → n≤11 → ninePositiveRowsIn n

/-- Finite-field rows with the two exclusions suffice on every required
number field, at the same prime already retaining the section vertex. -/
theorem ninePositiveRowCertificates_of_finiteField (rows : ninePositiveFiniteFieldRows) : ninePositiveRowCertificates := by
  intro K _ _ n lo hi A _
  obtain ⟨C,b,p,localRows⟩ := rows n lo hi
  obtain ⟨d,cert⟩ := ninePositive_residueExclusions K n lo A
  refine ⟨C,b,p,d,2,?_⟩
  intro B _ big F H data outside
  obtain ⟨t,nt,height,keep⟩ := cert B big F H data outside
  refine ⟨t,nt,height,?_⟩
  intro J _ good reduction geometry vertices
  unfold positiveFlagLocalRowsAt
  dsimp only
  intro k _ _ φ residue ψ nontriv
  obtain ⟨char,geo,flag,ground,_⟩ := reduction k φ residue
  obtain ⟨rank,cod,cmps⟩ := geometry k φ residue
  obtain ⟨_,sv,_,_⟩ := vertices k φ residue
  obtain ⟨linear,other⟩ := keep k φ (fun zero ↦ good (residue ▸ zero))
  rw [←ground] at flag other
  obtain ⟨O,openSet,estimate⟩ := localRows k (MvPolynomial.map φ F) (integralPlaneReduction H φ) ψ char nontriv geo
    (rank.trans data.rank) cod flag cmps linear other
  exact ⟨O,ground ▸ openSet,by rw [sv,←ground]; exact estimate⟩

end DimensionGrowth
