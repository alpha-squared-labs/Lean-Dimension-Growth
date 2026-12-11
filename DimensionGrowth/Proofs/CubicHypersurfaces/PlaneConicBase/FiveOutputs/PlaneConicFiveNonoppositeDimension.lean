/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeAmplitude
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreEndpoint
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Every nonopposite incidence is at most three-dimensional on the
marked open, including the rank-one double line and the zero level of
the ternary centre quadric. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem planeConicFive_quadricLevel {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    (A : Mat k 3) (sym : A.IsSymm) (rank : 1≤A.rank) (s : k) :
    dimAtMost {Z | quad A Z=s} 2 := by
  let Q := flagFrameQuadric A
  have nz : Q-C s≠0 := by
    intro eq
    have eff := flagFrameQuadric_effective A sym
    change effective Q=A.rank at eff
    rw [sub_eq_zero.mp eq] at eff
    have derivatives : (fun i : Fin 3 ↦ MvPolynomial.pderiv i (C s : Poly k 3))=fun _ ↦ 0 :=
      funext fun _ ↦ MvPolynomial.pderiv_C
    dsimp only [effective] at eff
    rw [derivatives] at eff
    have bottom : Submodule.span k (Set.range (fun _ : Fin 3 ↦ (0 : Poly k 3)))=⊥ :=
      le_antisymm (Submodule.span_le.mpr (fun _ ⟨_,h⟩ ↦ h ▸ Submodule.zero_mem _)) bot_le
    rw [bottom,finrank_bot] at eff
    omega
  simpa only [Q,map_sub,flagFrameQuadric_eval,eval_C,sub_eq_zero,Nat.cast_ofNat] using hypersurface_dimAtMost (d:=2) nz

/-- The original short-frequency incidence on both retained endpoints
has dimension at most three. For a zero-centre fibre its scalar projection
lies on the curve of fixed U and every scalar slice is a ternary quadric. -/
theorem planeConicFive_nonoppositeDimension {k : Type} [Field k] [NeZero (2:Alg k)] {n b : ℕ}
    (E : Endpoint k n 5 4) (A : Mat (Alg k) 3) (sym : A.IsSymm) (rank : 1≤A.rank)
    (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (size : complexity E.openSet b) (h l : Vec k n) :
    dimAtMost ((E.reduced h l true).domain 0) 3 := by
  classical
  let K := Alg k
  let p := (E.frame (extendVec (algebraMap k K) h)).2
  let v := normalCovector E.frame (extendVec (algebraMap k K) l)
  let U := -(v 1)/(p 0)^2
  let α := -(v 0+U*quad A (Fin.tail p))/U
  let R := planeConicFiveRegularCentre E h l
  let Z := (E.reduced h l true).domain 0 \ R
  have desc (z) (mem : z∈Z) := planeConicFive_nonoppositeZeroCentre E A out marked h l z mem.1 mem.2
  obtain ⟨d,rc⟩ := planeConicFive_regularCentreComplexity n b
  obtain ⟨a,base⟩ := E.reducedDomain_constructible h l true ⟨b,size⟩
  obtain ⟨c,complement⟩ := constructibleComplement_bound 6 d
  have complex : ∃ s,complexity Z s := ⟨_,base.inter (complement K R (rc k E size h l))⟩
  have small : dimAtMost Z 3 := by
    apply incidence_dimension_over_tail (d:=1) (e:=2) Z complex (zeroCentreScalarCurve U) (zeroCentreScalarCurve_dimAtMost U)
    · intro z hz
      obtain ⟨_,_,_,ρ,Y,nr,n1,eq,_⟩ := desc z hz
      have co : back z=(![U/ρ,U/(1-ρ)] : Vec K 2) := eq ▸ funext fun j ↦ Fin.append_right _ _ j
      change back z 0*back z 1=U*(back z 0+back z 1)
      rw [co]
      change (U/ρ)*(U/(1-ρ))=U*(U/ρ+U/(1-ρ))
      field_simp
      ring
    intro scal
    let ρ := U/scal 0
    let level := {Y : Vec K 3 | quad A Y=α*ρ*(1-ρ)}
    let G : Fin 4 → Poly K (3+0) := fun i ↦ (Fin.cons 0 (X : Fin 3 → Poly K 3) i)-C (ρ*p i)
    have inside : {x | Fin.append x scal∈Z}⊆parametrizedImage level G := by
      intro x hx
      obtain ⟨_,nu,_,r,Y,nr,n1,eq,qu⟩ := desc _ hx
      have scalar : scal 0=U/r := by
        have read := congrFun eq ((0:Fin 2).natAdd 4)
        simpa only [Fin.append_right,Matrix.cons_val_zero] using read
      have nU : U≠0 := nu
      have ratio : r=ρ := by dsimp only [ρ];rw [scalar];field_simp [nU]
      subst r
      refine ⟨Y,qu,0,funext fun i ↦ ?_⟩
      have head := congrFun eq (i.castAdd 2)
      rw [Fin.append_left,Fin.append_left] at head
      rw [head]
      have noFree : Fin.append Y (0 : Vec K 0)=Y := funext fun j ↦ Fin.append_left _ _ j
      cases i using Fin.cases with
      | zero => simp only [G,Fin.cons_zero,map_sub,eval_C,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; rfl
      | succ i => simp only [G,Fin.cons_succ,map_sub,eval_C,eval_X,noFree,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; rfl
    apply dimAtMost_of_affineDim_le
    exact (affineDim_mono inside).trans ((parametrizedImage_dimension level G).trans (by
      simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost
        (planeConicFive_quadricLevel A sym rank (α*ρ*(1-ρ)))))
  have regular : dimAtMost R 3 := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (planeConicFive_nonoppositeRegularDimension E A out size h l)).trans (by norm_num))
  exact dimAtMost_subset (fun x hx ↦ by by_cases on : x∈R
                                        · exact Or.inl on
                                        · exact Or.inr ⟨hx,on⟩) (dimAtMost_union regular small)

open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The cutoffs from degree three to six transfer to the original sum
on the entire marked pair. Degree six always suffices, including on the
exceptional zero-centre supports. -/
theorem planeConicFive_nonoppositeAmplitude (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (E : Endpoint k 9 5 4) (A : Mat (Alg k) 3), A.IsSymm → 1≤A.rank →
        (∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x) → E.normalOpen={x | x 0≠0} →
        complexity E.openSet b → ∀ (h l : Vec k 9) (ψ : AddChar k ℂ),ψ≠1 →
          ‖E.original ψ h l true‖ ≤ C*residueSize k^6 ∧
          ∀ u : ℕ, 3≤u → u≤6 → (∀ i>u,(base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i=0) →
            ‖E.original ψ h l true‖ ≤ C*residueSize k^((3:ℝ)+u/2) := by
  obtain ⟨p,C,pos,arith⟩ := orth (max 9 b)
  refine ⟨max 2 p,C,pos,?_⟩
  intro k _ _ high E A sym rank out mask size h l ψ nt
  have odd : ringChar k≠2 := by omega
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have marked (x) (hx : x∈E.normalOpen) : x 0≠0 := by rwa [mask] at hx
  have cap := planeConicFive_nonoppositeDimension E A sym rank out marked size h l
  have cx := size.enlarge (le_max_right 9 b)
  have transfer (u : ℕ) (cut : ∀ i>u,(base.withGeometricRanks ι).rank (E.reduced h l true) ψ 0 i=0) :
      ‖E.original ψ h l true‖ ≤ C*residueSize k^((3:ℝ)+u/2) := by
    have bound := arith k (by omega) 9 5 4 E (le_max_left ..) cx (planeConicFive_markedComplement E mask)
      ψ h l true u nt cut
    convert bound using 1
    norm_num
  refine ⟨?_,fun u _ _ ↦ transfer u⟩
  have cutoff (i : ℕ) (late : i>6) := E.geometricRanks_reduced_above_dimension h l true ⟨_,cx⟩ base odd ι ψ cap late
  simpa only [show (3:ℝ)+(6:ℕ)/2=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] using transfer 6 cutoff

end DimensionGrowth
