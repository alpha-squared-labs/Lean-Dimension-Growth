/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveRationalFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection

/-! The two active ten-variable models in the endpoint incidence estimates for quadratic outputs.
Both scalar loci are estimated in the same original coordinates. Extra vertex variables are lifted
before applying the two-prime count over a fixed number field. -/

public noncomputable section
open MvPolynomial NumberField Module Matrix
open scoped Classical
namespace DimensionGrowth

private theorem twoThreeOfLargeChar (k : Type) [Field k] (char : 3<ringChar k) :
    (2:k)≠0 ∧ (3:k)≠0 :=
  ⟨Ring.two_ne_zero (by omega),fun z ↦ char.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using z)))⟩

/-- On the twenty effective shift and frequency coordinates, the entire
centered correlation has the five nonopposite rows and the opposite
rank table, at the fifth scale. -/
theorem activeSquare_effectiveRows (top : Claim.topDegreeTwists) :
    ∃ (C : ℝ) (b p₀ : ℕ), 0<C ∧ 3≤p₀ ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀<ringChar k → ∀ (F : Poly k 10),F.IsHomogeneous 3 → geomNormal F 4 6 activeSquareSystem →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        correlationFT ψ (centered F Set.univ) (front z) (back z)) finiteBaseSixCorrelationTable b C := by
  obtain ⟨C,b,p,cp,ordinary⟩ := sixQuaternary_squareNonoppositeRows twoEndpointGeometry top
  obtain ⟨d,_,opposite⟩ := activeSquare_oppositeFixedRows quadraticAndScalarSums_proved
  refine ⟨C+2,b+d,max 3 p,by linarith,le_max_left ..,?_⟩
  rintro k _ _ large F hom ⟨M,model,c,l,active,rfl⟩ ψ nt
  have char : 3<ringChar k := (le_max_left ..).trans_lt large
  obtain ⟨two,three⟩ := twoThreeOfLargeChar k char
  let : NeZero (2:k) := ⟨two⟩
  let : NeZero (3:k) := ⟨three⟩
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr two⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr three⟩
  obtain ⟨e,H,N,L,T,onto,values,outputs,phase⟩ := activeSquare_rationalFrame hom c l active model
  exact centeredCorrelation_rows_of_scalarRows F ψ nt cp.le (by norm_num : (0:ℝ)≤2)
    (ordinary k ((le_max_right ..).trans_lt large) F e H N L T onto values outputs phase ψ nt)
    (opposite k F ψ hom ⟨c,l,active,model⟩ nt (by omega))

/-- The original finite-field rows hold with an arbitrary number of
vertex coordinates. The deleted shift plane is exactly the vector
vertex of the original equation. -/
theorem activeSquare_originalRows (top : Claim.topDegreeTwists) (n : ℕ) :
    ∃ (C : ℝ) (b p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k n),geoForm 3 F → geomNormal F 4 6 activeSquareSystem →
      effective F=10 ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun z : Vec k (n+n) ↦
        if front z∈vertex F then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z))
        (quotientFrequencyTable (n-10) finiteBaseSixCorrelationTable) b C := by
  obtain ⟨C,b,p,cp,three,estimate⟩ := activeSquare_effectiveRows top
  obtain ⟨d,lift⟩ := centeredCorrelation_quotientRows 10 n b
  refine ⟨C,d,p,cp,?_⟩
  intro k _ _ large F geo model
  have char := three.trans_lt large
  obtain ⟨ntwo,nthree⟩ := twoThreeOfLargeChar k char
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr ntwo⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr nthree⟩
  have essential (M : NormalForms (Alg k) 4 6) (G : Poly (Alg k) 10) :
      activeSquareSystem M → M.hasModel G → G.IsHomogeneous 3 → effective G=10 := by
    rintro ⟨c,l,active,rfl⟩ form hom
    exact activeSquare_effective hom c l active form
  obtain ⟨rank,G,L,onto,eq,geoG,present⟩ := normalForms_residueQuotient _ essential char geo model
  refine ⟨rank,fun ψ nt ↦ ?_⟩
  have source := lift k L onto G ψ nt C _ cp.le (estimate k large G geoG.1 present ψ nt)
  have which (x : Vec k n) : x∈vertex F ↔ L x=0 := by
    rw [surjectiveQuotient_vertex_of_effective L onto G eq rank]
    rfl
  simpa only [which,←eq] using source

/-- Both active residuals satisfy the sharp count over every fixed
number field assuming the top-degree additive twist estimate `Claim.topDegreeTwists` and
the indicated arithmetic inputs. The presentation can be geometric. -/
theorem activeSquare_geometricCount (top : Claim.topDegreeTwists) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 activeSquareSystem) := by
  by_cases enough : 10≤n
  swap
  · refine ⟨1,one_pos,?_⟩
    rintro F _ _ _ ⟨M,⟨L,onto,_⟩,_⟩
    have dims := LinearMap.finrank_le_finrank_of_surjective onto
    exact (enough (by simpa [finrank_prod] using dims)).elim
  obtain ⟨C,b,p₀,cp,rows⟩ := activeSquare_originalRows top n
  let table := quotientFrequencyTable (n-10) finiteBaseSixCorrelationTable
  obtain ⟨c,sp,B₀,box⟩ := scaledTable_goodPrimeBox budget diff K n b C table (1/5) (by norm_num) (by norm_num)
    (quotientFrequency_fifthExponent enough _ finiteBaseSixCorrelation_fifth)
  apply sharp_of_scaledIntegralBoxes K n _ (fun geo nz model ↦ geomNormal_cubic_scale geo.1 nz model)
  intro A hA
  refine cubicIntegralBox_of_residueEstimate good K n p₀ (fun _ _ G ↦ geomNormal G 4 6 activeSquareSystem)
    (4/5) (6/5) (by norm_num) (by norm_num) (activeSquare_reductionCertificate K n) ⟨c,sp,B₀,?_⟩ A hA
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
  intro F hom nonzero char G geo model
  have rank := (rows _ char G geo model).1
  apply box B high P Q (by simpa only [show (1-(1:ℝ)/5)=4/5 by norm_num] using small)
    (by simpa only [show (1+(1:ℝ)/5)=6/5 by norm_num] using big) apart F hom nonzero
    (by change 2≤(1/5:ℝ)*(effective G:ℝ);rw [rank];norm_num)
  intro _ ψ nt
  refine ⟨_,(rows _ char G geo model).2 ψ nt,?_⟩
  intro h away l
  change h∉vertex G at away
  simp only [show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),ite_eq_right away]
  exact le_rfl

/-- Put the two active residuals in square coordinates over their
field of presentation, retaining all original vertex directions. -/
theorem quaternaryTernaryActive_normal {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (condition : quaternaryTernaryActiveResidual F) :
    ∃ M : NormalForms k 4 6,M.hasModel F ∧ activeSquareSystem M := by
  have normal (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0)
      (present : presents F (fun b : Vec k 6 × (Vec k 3 × k) ↦ dot b.1 (sixTernarySquare b.2.1)+
        c*b.2.2^3+b.2.2^2*dot l b.2.1)) : ∃ M : NormalForms k 4 6,M.hasModel F ∧ activeSquareSystem M := by
    let U : (Vec k 3 × k) →ₗ[k] Vec k 4 := LinearMap.pi (Fin.cons (LinearMap.snd k (Vec k 3) k)
      (fun i ↦ (LinearMap.proj i).comp (LinearMap.fst k (Vec k 3) k)))
    have tail (b : Vec k 3 × k) : Fin.tail (U b)=b.1 := by
      funext i
      rfl
    have sur : Function.Surjective U := fun w ↦ ⟨(Fin.tail w,w 0),by
      rw [←Fin.cons_self_tail w]
      funext i
      cases i using Fin.cases <;> rfl⟩
    obtain ⟨L,onto,phase⟩ := present
    let N := activeSquareNormal c l
    let P := (LinearMap.id (R:=k) (M:=Vec k 6)).prodMap U
    have form : N.hasModel F := by
      refine ⟨P.comp L,?_,fun x ↦ ?_⟩
      · refine (show Function.Surjective P from ?_).comp onto
        rintro ⟨a,w⟩
        obtain ⟨u,rfl⟩ := sur w
        exact ⟨(a,u),rfl⟩
      change eval x F=dot (L x).1 (N.mapValue (U (L x).2))+eval (U (L x).2) N.residual
      rw [show N=_ from rfl,activeSquare_output,activeSquare_residual,tail]
      change eval x F=dot (L x).1 (sixTernarySquare (L x).2.1)+(c*(L x).2.2^3+(L x).2.2^2*dot l (L x).2.1)
      rw [←add_assoc]
      exact phase x
    exact ⟨N,form,c,l,active,rfl⟩
  rcases condition with ⟨c,nz,present⟩ | ⟨ell,nz,present⟩
  · apply normal c 0 (Or.inl nz)
    simpa only [show ∀ x : Vec k 3,dot 0 x=0 from fun _ ↦ zero_dotProduct _,mul_zero,add_zero] using present
  · let e := dotProductEquiv k (Fin 3)
    let l := e.symm ell
    have read (x : Vec k 3) : dot l x=ell x := DFunLike.congr_fun (e.apply_symm_apply ell) x
    apply normal 0 l (Or.inr (e.symm.map_ne_zero_iff.mpr nz))
    simpa only [read,zero_mul,add_zero] using present

/-- Convert the two forms obtained from the cubic's common radical to
the geometric family used in the sieve. -/
theorem quaternaryTernaryActive_geometric {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (condition : quaternaryTernaryActiveResidual F) : geomNormal F 4 6 activeSquareSystem := by
  obtain ⟨_,model,c,l,active,rfl⟩ := quaternaryTernaryActive_normal condition
  exact ⟨_,NormalForms.geometricModel_hasModel _ model,activeSquareSystem_geometric c l active⟩

/-- The point bound for a descended singular plane follows from the sharp count for systems whose
geometric projective base contains a line, together with its already separated finite-base and
nine-variable branches and the top-degree estimate. -/
theorem descendedSingularPlane_of_baseLine (finiteBase : Claim.finiteBaseSixOutputs)
    (ternary : Claim.sixIndependentTernaryQuadrics) (top : Claim.topDegreeTwists) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (baseLine : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),sharp K n (fun F _ ↦
      ∃ H : NormalForms K 4 6,H.hasModel F ∧ H.geometricModel.base.Infinite)) : Claim.descendedSingularPlane := by
  apply descendedSingularPlane_of_baseLine_and_activeResidual finiteBase ternary baseLine
  intro K _ _ n
  obtain ⟨C,cp,count⟩ := activeSquare_geometricCount top good budget diff K n
  exact ⟨C,cp,fun F geo B big residual ↦ count F geo B big (quaternaryTernaryActive_geometric residual)⟩

end DimensionGrowth
