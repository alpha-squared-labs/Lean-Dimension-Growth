/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoHessianMask
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoStandardFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeHigh
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata

/-! The mixed rank-two quadric in the single-line count with surface image on the original residue field.
The two endpoint tests are both the same intrinsic Hessian-rank test. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k] {n : ℕ}

def rankTwoPresentation (F : Poly k n) : Prop :=
  ∃ M : NormalForms k 4 4,M.hasModel F ∧ Nonempty (RankTwoModel M)

theorem rankTwoPresentation_standard [NeZero (2:k)] {F : Poly k n} (model : rankTwoPresentation F) :
    ∃ (G : Poly k 4) (hg : G.IsHomogeneous 3),(rankTwoNormal G hg).hasModel F := by
  obtain ⟨M,⟨L,onto,form⟩,⟨D⟩⟩ := model
  obtain ⟨J,values⟩ := D.standardFrame
  let G := linearPullback J.symm.toLinearMap M.residual
  let U := cotranspose D.output.symm
  let R := U.prodCongr J
  refine ⟨G,homogeneous_linearPullback J.symm.toLinearMap M.cubic,
    R.toLinearMap.comp L,R.surjective.comp onto,fun x ↦ ?_⟩
  let z := (L x).2
  let v := (L x).1
  change eval x F=dot (U v) (fun i ↦ eval (J z) (rankTwoForms k i))+eval (J z) G
  rw [funext (rankTwoForms_eval (J z)),←values,cotranspose_dot,D.output.symm_apply_apply,
    eval_linearPullback,show J.symm.toLinearMap (J z)=z from J.symm_apply_apply _]
  exact form x

/-- The eight-coordinate table needs no descended coordinate system or
open-set certificate. Both endpoints are cut by the original cubic. -/
theorem rankTwo_hessianRows_eight_of_open (H : EtaleData) (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8),F.IsHomogeneous 3 → rankTwoPresentation (geometric F) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | 6≤(hessian F x).rank}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) ExceptionalFour.traceTable d C := by
  obtain ⟨c,small⟩ := hessianRankLt_complexity 8 6
  obtain ⟨a,openBound⟩ := constructibleComplement_bound 8 c
  obtain ⟨r,m,mp,estimate⟩ := DimensionGrowth.EndpointOrthogonality.eightPairedEstimate_of_open hEndpointOrthogonality a
  obtain ⟨C,d,p,pos,bound⟩ := geometricNonoppositeRows_of_pairEstimate H fourier fibre a m mp
  refine ⟨C,d,max (max p r) 2,pos,?_⟩
  intro k _ _ high F hom model ψ nt
  let K := Alg k
  have two : ringChar k≠2 := ne_of_gt ((le_max_right ..).trans_lt high)
  let _ : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero two)⟩
  obtain ⟨G,hg,L,sur,form⟩ := rankTwoPresentation_standard model
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr sur,sur⟩
  let M := rankTwoNormal G hg
  let O := {x : Vec K 8 | 6≤(hessian (geometric F) x).rank}
  let U := {x : Vec K 4 | x 0≠0 ∨ x 1≠0}
  have eq (x) : x∈O ↔ (e x).2∈U := rankTwo_hessianMask (geometric F) (hom.map _) G hg e form x
  have cx : complexity O a := by
    have comp : O={x : Vec K 8 | (hessian (geometric F) x).rank<6}ᶜ := Set.ext fun x ↦ (show 6≤(hessian (geometric F) x).rank ↔ ¬(hessian (geometric F) x).rank<6 from not_lt.symm)
    exact comp ▸ openBound K _ (small K _ (hom.map _))
  have stable (σ : K ≃ₐ[k] K) (x) : extendVec σ.toRingHom x∈O ↔ x∈O := by
    have fixed : map σ.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map,show σ.toRingHom.comp (algebraMap k K)=algebraMap k K from RingHom.ext σ.commutes]
    have move := mappedHessian σ.toRingHom (geometric F) x
    rw [fixed] at move
    change 6≤(hessian (geometric F) (extendVec σ.toRingHom x)).rank ↔ _
    rw [move,mappedMatrix_rank]
    rfl
  let E : Endpoint k 8 4 4 := ⟨F,O,U,e,M.outputs,M.quadratic,G,hg,eq,stable,form⟩
  have nz (x) (hx : x∈U) : (endpointNormalForms E M.independent).mapValue x≠0 := by
    intro zero
    rcases hx with live|live
    · exact pow_ne_zero 2 live (((rankTwoForms_eval x 0).symm.trans (congrFun zero 0)))
    · exact pow_ne_zero 2 live (((rankTwoForms_eval x 2).symm.trans (congrFun zero 2)))
  let N := rankTwoNormal (0 : Poly k 4) (isHomogeneous_zero ..)
  have over (i) : E.H i = geometric (N.outputs i) := by
    fin_cases i <;> simp [E,M,N,rankTwoNormal,rankTwoForms,geometric]
  have high' : max p r < ringChar k := (le_max_left ..).trans_lt high
  have pair := estimate k ((le_max_right ..).trans_lt high') E cx
    (hessianRankGe_complement_algebraic (geometric F) 6) ψ nt
  have rows := bound k ((le_max_left ..).trans_lt high') E M.independent N over
    (rankTwoNormal_model G hg) nz cx ψ nt pair
  have mask : {x | geomGrid E.openSet x}={x | 6≤(hessian F x).rank} := Set.ext fun x ↦
    show 6≤(hessian (geometric F) (extendVec (algebraMap k K) x)).rank ↔ _ from by rw [geometricHessian_rank];rfl
  simpa only [original_pair_scalarPiece,mask,ExceptionalFour.traceTable_values] using rows

theorem rankTwo_hessianRows_eight (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 8),F.IsHomogeneous 3 → rankTwoPresentation (geometric F) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun z : Vec k (8+8) ↦ scalarPiece ψ F {x | 6≤(hessian F x).rank}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) ExceptionalFour.traceTable d C :=
  rankTwo_hessianRows_eight_of_open H hEndpointOrthogonality fourier fibre

/-- Removing every vertex in the original residue field preserves the
geometric rank-two presentation on the quotient. -/
theorem rankTwo_residueQuotient [Fintype k] {F : Poly k n} (char : 3<ringChar k)
    (geo : geoForm 3 F) (cod : singularCodim F 3) (model : rankTwoPresentation (geometric F)) :
    effective F=8 ∧ ∃ (W : Poly k 8) (P : Vec k n →ₗ[k] Vec k 8),Function.Surjective P ∧
      F=linearPullback P W ∧ geoForm 3 W ∧ rankTwoPresentation (geometric W) := by
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp z))
  let : NeZero (2:Alg k) := ⟨by simpa only [Nat.cast_ofNat,map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (nz 2 (by decide) (by decide))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [Nat.cast_ofNat,map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (nz 3 (by decide) (by decide))⟩
  obtain ⟨M,⟨L,onto,values⟩,shape⟩ := model
  obtain ⟨d,dim,ar⟩ := cod
  have eff := SingleLineRankOneQuadric.fourNormal_effective (geo.1.map _) M ⟨L,onto,values⟩ dim (by omega)
  have every (W : Poly (Alg k) 8) (m : M.hasModel W) : effective W=8 := by
    obtain ⟨J,sj,eq⟩ := m
    have rk : finrank (Alg k) (Vec (Alg k) 8)=finrank (Alg k) (Vec (Alg k) 4 × Vec (Alg k) 4) := by simp [finrank_prod]
    let E := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rk).mpr sj,sj⟩
    let R := E.symm.toLinearMap.comp L
    have h (x) : eval x (geometric F)=eval (R x) W := by
      rw [eq,show J (R x)=L x from E.apply_symm_apply _]
      exact values x
    exact (surjectiveQuotient_effective R (E.symm.surjective.comp onto) h).symm.trans eff
  obtain ⟨rk,W,P,sp,eq,gw,N,has,nh⟩ := normalForms_residueQuotient (fun A ↦ A=M)
    (fun _ W equal has _ ↦ every W (equal ▸ has)) char geo ⟨M,⟨L,onto,values⟩,rfl⟩
  subst N
  exact ⟨rk,W,P,sp,eq,gw,M,has,shape⟩

/-- The quarter-scale nonopposite table at every original displacement
and frequency with all vertex coordinates retained. -/
theorem rankTwo_hessianRows_of_open (H : EtaleData) (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (n : ℕ) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → singularCodim F 3 → rankTwoPresentation (geometric F) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | 6≤(hessian F x).rank}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
        (quotientFrequencyTable (n-8) ExceptionalFour.traceTable) d C := by
  obtain ⟨C,b,p,pos,base⟩ := rankTwo_hessianRows_eight_of_open H hEndpointOrthogonality fourier fibre
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 8 n b
  refine ⟨C,d,max p 3,pos,?_⟩
  intro k _ _ high F geo cod model ψ nt
  have char : 3<ringChar k := (le_max_right ..).trans_lt high
  obtain ⟨_,G,L,onto,eq,gg,form⟩ := rankTwo_residueQuotient char geo cod model
  have rows := base k ((le_max_left ..).trans_lt high) G gg.1 form ψ nt
  rw [eq]
  have cut : {x | 6≤(hessian (linearPullback L G) x).rank}=L ⁻¹' {x | 6≤(hessian G x).rank} := by
    ext x
    change 6≤(hessian (linearPullback L G) x).rank ↔ 6≤(hessian G (L x)).rank
    rw [cubicHessian_rank_surjectivePullback L onto gg.1 x]
  rw [cut]
  exact lift k L onto ψ nt G _ (fun _ _ b r ↦ b*r*(b+r)≠0) C _ pos.le rows

theorem rankTwo_hessianRows (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) (n : ℕ) :
    ∃ (C : ℝ) (d p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → singularCodim F 3 → rankTwoPresentation (geometric F) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | 6≤(hessian F x).rank}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
        (quotientFrequencyTable (n-8) ExceptionalFour.traceTable) d C :=
  rankTwo_hessianRows_of_open H hEndpointOrthogonality fourier fibre n

end DimensionGrowth.SingleLineOrdinaryRuling
