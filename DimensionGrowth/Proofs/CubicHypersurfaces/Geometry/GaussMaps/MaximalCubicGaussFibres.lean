/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointExceptionalDirections
import all DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarDisplacementStrata
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.BigOperators.Associated

/-! A maximal Gauss fibre forces its tangent hyperplane to contain a
top-dimensional component of the singular cone. Choosing one nonvertex
direction on each such component gives one proper cut for all these
Gauss fibres, independently of the shift. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {F : Poly k n}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A large Gauss fibre at v forces the tangent equation with normal v to
vanish on an entire maximal singular component. The prime is minimal in
the original singular ideal and has full affine singular dimension. -/
theorem maximalGaussFibre_singularPrime (hom : F.IsHomogeneous 3) {e : ℕ}
    (sing : dimAtMost (singularCone F) e) (v : Vec k n) (nv : v≠0)
    (big : ¬dimAtMost (cubicGaussDirection F v) e) :
    ∃ R ∈ (vanishingIdeal k (singularCone F)).minimalPrimes,
      ringKrullDim (Poly k n ⧸ R) = (e : WithBot ℕ∞) ∧ linForm v∈R := by
  classical
  let S := cubicGaussDirection F v
  obtain ⟨j,pivot⟩ := Function.ne_iff.mp nv
  change v j≠0 at pivot
  let L := linForm v
  let Cg (i : Fin n) := C (v j)*pderiv i F-C (v i)*pderiv j F
  let J : Ideal (Poly k n) := Ideal.span (insert F (insert L (Set.range Cg)))
  have inJ : ∀ G∈insert F (insert L (Set.range Cg)), G∈J := fun _ mem ↦ Ideal.subset_span mem
  have lin : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i
  have eqs : J ≤ vanishingIdeal k S := by
    apply Ideal.span_le.mpr
    rintro G (rfl|rfl|⟨i,rfl⟩) w ⟨onF,a,na,grad⟩
    · exact onF
    · have euler := congrArg (eval w) hom.sum_X_mul_pderiv
      have eq : w ⬝ᵥ gradientAt F w=3*eval w F := by
        simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat] using euler
      rw [onF,mul_zero,grad,dotProduct_smul,smul_eq_mul] at eq
      have zero := (mul_eq_zero.mp eq).resolve_left na
      change eval w (linForm v)=0
      simpa [linForm,dotProduct,mul_comm] using zero
    · have gi (u) : eval w (pderiv u F)=a*v u := congrFun grad u
      change eval w (Cg i)=0
      simp [Cg,gi]
      ring
  have homogeneous : J.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
    apply Ideal.homogeneous_span
    rintro G (rfl|rfl|⟨i,rfl⟩)
    · exact ⟨3,hom⟩
    · exact ⟨1,lin⟩
    · exact ⟨2,((show (pderiv i F).IsHomogeneous 2 from hom.pderiv).C_mul _).sub
        ((show (pderiv j F).IsHomogeneous 2 from hom.pderiv).C_mul _)⟩
  have bound := dimAtMost_of_affineDim_le S ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n))
  obtain ⟨r,size,le⟩ := bound.resolve_left (fun empty ↦ big (Or.inl empty))
  have high : e+1≤r := by
    by_contra! small
    exact big (Or.inr ⟨r,size,by omega⟩)
  have proper : J ≠ ⊤ := by
    intro top
    have one := eqs (show (1 : Poly k n)∈J from top ▸ Submodule.mem_top)
    obtain ⟨w,hw⟩ := Set.ne_empty_iff_nonempty.mp (fun empty ↦ big (Or.inl empty))
    exact (one_ne_zero : (1:k)≠0) (by simpa using one w hw)
  obtain ⟨P,pmin,top⟩ := maximal_quotient_component J proper
  let O := vanishingIdeal k ({0} : Set (Vec k n))
  have homP := homogeneous_minimal_prime homogeneous pmin
  have through : P≤O := by
    intro G hG
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 G=0
    rw [eval_zero]
    by_contra nz
    have mem := homogeneousComponent_mem_of_mem homP hG 0
    rw [homogeneousComponent_zero] at mem
    exact pmin.isPrime.ne_top (P.eq_top_of_isUnit_mem mem ((isUnit_iff_ne_zero.mpr nz).map C))
  have quad : (pderiv j F).IsHomogeneous 2 := hom.pderiv
  have atZero : pderiv j F ∈ O := by
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 (pderiv j F)=0
    rw [eval_zero]
    exact quad.coeff_eq_zero (d:=0) (by simp)
  obtain ⟨Q,pr,pq,cut,lower⟩ := successiveCuts_dimension O [pderiv j F]
    (by simpa using atZero) P pmin.isPrime through
  have : Q.IsPrime := pr
  have jQ : J≤Q := pmin.le.trans pq
  have lQ := jQ (inJ L (Set.mem_insert_of_mem _ (Set.mem_insert ..)))
  have inc : zeroLocus k Q ⊆ singularCone F := by
    intro w hw
    refine ⟨hw F (jQ (inJ F (Set.mem_insert ..))),fun i ↦ ?_⟩
    have val : eval w (pderiv j F)=0 := hw _ (cut _ List.mem_cons_self)
    have cross : eval w (Cg i)=0 := hw _ (jQ (inJ (Cg i)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))))
    simpa [Cg,val,pivot] using cross
  let I := vanishingIdeal k (singularCone F)
  have iq : I≤Q := (vanishingIdeal_anti_mono inc).trans_eq (IsPrime.vanishingIdeal_zeroLocus Q)
  obtain ⟨R,rmin,rq⟩ := Ideal.exists_minimalPrimes_le iq
  have : R.IsPrime := rmin.isPrime
  have dP : ((e:WithBot ℕ∞)+1) ≤ ringKrullDim (Poly k n ⧸ P) := calc
    _ ≤ (r : WithBot ℕ∞) := by exact_mod_cast high
    _ = affineDim S := size.symm
    _ ≤ ringKrullDim (Poly k n ⧸ J) := ringKrullDim_le_of_surjective (Ideal.Quotient.factor eqs)
      (Ideal.Quotient.factor_surjective _)
    _ = _ := top.symm
  have lo : (e : WithBot ℕ∞) ≤ ringKrullDim (Poly k n ⧸ Q) :=
    (ENat.WithBot.add_le_add_natCast_right_iff (c:=1)).mp (by simpa using dP.trans lower)
  have upper : ringKrullDim (Poly k n ⧸ R) ≤ (e : WithBot ℕ∞) :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor rmin.le)
      (Ideal.Quotient.factor_surjective _)).trans (affineDim_le_of_dimAtMost sing)
  refine ⟨R,rmin,upper.antisymm (lo.trans (ringKrullDim_le_of_surjective
    (Ideal.Quotient.factor rq) (Ideal.Quotient.factor_surjective _))),?_⟩
  by_contra missed
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor rq)
    (Ideal.Quotient.factor_surjective _) (mem_nonZeroDivisors_of_ne_zero
      (show Ideal.Quotient.mk R L≠0 from fun z ↦ missed (Ideal.Quotient.eq_zero_iff_mem.mp z)))
    (show Ideal.Quotient.factor rq (Ideal.Quotient.mk R L)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr lQ)
  exact Nat.not_succ_le_self e (by exact_mod_cast (add_le_add_left lo 1).trans (drop.trans upper))

/-- Select a nonvertex direction on each top singular component. The
product of their quadratic polars vanishes at every input whose gradient
has a maximal fibre, and the cubic does not divide this product. -/
theorem maximalGaussFibre_properPolarCut (hom : F.IsHomogeneous 3) (irr : Irreducible F) {e : ℕ}
    (sing : dimAtMost (singularCone F) e) (smallVertex : n-effective F<e) :
    ∃ H : Poly k n, ¬ F ∣ H ∧ ∀ h, gradientAt F h≠0 →
      ¬ dimAtMost (cubicGaussDirection F (gradientAt F h)) e → eval h H=0 := by
  classical
  let I := vanishingIdeal k (singularCone F)
  let T := {P : Ideal (Poly k n) | P∈I.minimalPrimes ∧ ringKrullDim (Poly k n ⧸ P)=(e : WithBot ℕ∞)}
  let : Finite T := ((I.finite_minimalPrimes_of_isNoetherianRing _).subset (t:=T) fun _ h ↦ h.1).to_subtype
  let := Fintype.ofFinite T
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have outside (P : T) : ∃ u∈zeroLocus k P.val, polar F u≠0 := by
    by_contra! all
    have sub : zeroLocus k P.val ⊆ (D.ker : Set (Vec k n)) := fun u hu ↦ all u hu
    have : P.val.IsPrime := P.property.1.isPrime
    have dim : affineDim (zeroLocus k P.val)=e := by
      rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
      exact P.property.2
    have cap := affineDim_mono sub
    rw [dim,subspace_affineDim] at cap
    have big : e≤finrank k D.ker := by exact_mod_cast cap
    have dims : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
    omega
  choose u onP nonzero using outside
  let H := ∏ P : T, polar F (u P)
  have proper (P : T) : ¬ F ∣ polar F (u P) := by
    intro dvd
    have size := totalDegree_le_of_dvd_of_isDomain dvd (nonzero P)
    rw [hom.totalDegree irr.ne_zero,(cubicPolar_homogeneous hom _).totalDegree (nonzero P)] at size
    omega
  refine ⟨H,irr.prime.not_dvd_finsetProd fun P _ ↦ proper P,?_⟩
  intro h smooth big
  obtain ⟨R,min,top,tangent⟩ := maximalGaussFibre_singularPrime hom sing _ smooth big
  let P : T := ⟨R,min,top⟩
  have orth : eval (u P) (linForm (gradientAt F h))=0 := onP P _ tangent
  have val : eval h (polar F (u P))=0 := by
    rw [eval_polar_eq_dot_gradient]
    simpa [linForm,dot,mul_comm] using orth
  exact (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ P) val)

/-- The exceptional midpoint displacement cone in singular codimension four has affine dimension
at most `n−2` under the stated ambient and vertex bounds. -/
theorem exceptionalMidpoint_globalDimension (cuts : Claim.codimFourShifts)
    {K : Type} [Field K] [CharZero K] {n b : ℕ} {F : Poly K n} (hn : 10≤n) (ambient : n=b+6)
    (geo : geoForm 3 F) (cod : singularCodim F 4) (vertexDim : n-effective F<b) :
    dimAtMost (exceptionalT (geometric F) b) (n-2:ℕ) := by
  obtain ⟨e,dim,arith⟩ := cod
  have se : e=b+1 := by omega
  have sd : dimAtMost (singularCone (geometric F)) (b+1:ℕ) := Or.inr ⟨e,dim,by exact_mod_cast se.le⟩
  have ve : effective (geometric F)=effective F := effective_baseChange F
  have small : n-effective (geometric F)<b+1 := by rw [ve];omega
  obtain ⟨H,proper,cut⟩ := maximalGaussFibre_properPolarCut (geo.1.map _) geo.2 sd small
  exact exceptionalMidpoint_dimension_of_gaussCut cuts hn ambient geo ⟨e,dim,arith⟩ vertexDim H proper
    (fun h _ smooth large ↦ cut h smooth large)

/-- The dimension bound instantiated with the already proved codimension-four
shift estimates, with no external geometric input remaining. -/
theorem exceptionalMidpoint_dimension {K : Type} [Field K] [CharZero K] {n b : ℕ} {F : Poly K n}
    (hn : 10≤n) (ambient : n=b+6) (geo : geoForm 3 F) (cod : singularCodim F 4)
    (vertexDim : n-effective F<b) : dimAtMost (exceptionalT (geometric F) b) (n-2:ℕ) :=
  exceptionalMidpoint_globalDimension codimFourShifts_geometry hn ambient geo cod vertexDim

/-- Only the geometric classification of top cubic components remains
in `Claim.topShiftComponents` after the dimension of the full exceptional cone is proved. -/
theorem topShiftComponents_of_cubicClassification (cuts : Claim.codimFourShifts)
    (remaining : ∀ (K : Type) [Field K] [CharZero K] (n b : ℕ) (F : Poly K n), 10≤n → n=b+6 →
      geoForm 3 F → singularCodim F 4 → n-effective F<b → let G := geometric F
      ∀ C, topComponent (exceptionalT G b) C (n-2) → coneDegree C (n-3) 3 →
        (Submodule.span (Alg K) C=⊤ ∧ scroll C) ∨
          ∃ u : Fin (n-1) → Vec (Alg K) n, LinearIndependent (Alg K) u ∧
            Submodule.span (Alg K) (Set.range u)=Submodule.span (Alg K) C ∧ effective (restricted G u)≤6) :
    Claim.topShiftComponents := by
  intro K _ _ n b F hn ambient geo cod vertexDim
  exact ⟨exceptionalMidpoint_globalDimension cuts hn ambient geo cod vertexDim,
    remaining K n b F hn ambient geo cod vertexDim⟩

end DimensionGrowth
