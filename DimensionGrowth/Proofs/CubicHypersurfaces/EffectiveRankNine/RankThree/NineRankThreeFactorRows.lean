/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorRegular
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorZeroCentre
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorPair
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! The exceptional rank-three regular-centre estimate is supported
on the original displacement-frequency grid. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

theorem rankThree_factor_regularSupport {k : Type} [Field k]
    (L : Vec k 6 →ₗ[k] Vec k 3) (surj : Function.Surjective L) :
    ∃ S : Set (Vec (Alg k) (9+9)),complexity S 21 ∧ codimAtLeast S 1 ∧
      ∀ z : Vec k (9+9),(∃ μ : k,back (m:=6) (front (n:=9) z)=μ • L (front (n:=3) (back (m:=9) z))) →
        geomGrid S z := by
  let f : Vec k 18 →ₗ[k] Vec k 3 := LinearMap.funLeft k k (fun i : Fin 3 ↦ (i.natAdd 6).castAdd 9)
  let g : Vec k 18 →ₗ[k] Vec k 6 := LinearMap.funLeft k k (fun i : Fin 6 ↦ (i.castAdd 3).natAdd 9)
  let P (i : Fin 3) := functionalPolynomial ((LinearMap.proj i).comp f)
  let V (i : Fin 3) := functionalPolynomial ((LinearMap.proj i).comp (L.comp g))
  let Q := P 0*V 1-P 1*V 0
  have value (z : Vec k 18) : eval z Q=f z 0*L (g z) 1-f z 1*L (g z) 0 := by
    simp [Q,P,V,eval_functionalPolynomial]
  obtain ⟨v,hv⟩ := surj ![0,1,0]
  let t : Vec k 3 := ![1,0,0]
  let z₀ := Fin.append (Fin.append (0 : Vec k 6) t) (Fin.append v (0 : Vec k 3))
  have ft : f z₀=t := by funext i;change Fin.append _ _ _=_;rw [Fin.append_left,Fin.append_right]
  have gv : g z₀=v := by funext i;change Fin.append _ _ _=_;rw [Fin.append_right,Fin.append_left]
  have nz : Q≠0 := by
    intro h
    have z := value z₀
    rw [h,map_zero,ft,gv,hv] at z
    simp [t] at z
  let R := geometric Q
  have nR : R≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap k (Alg k)).injective)).mpr nz
  have ph (i : Fin 3) : (P i).IsHomogeneous 1 := functionalPolynomial_hom _
  have vh (i : Fin 3) : (V i).IsHomogeneous 1 := functionalPolynomial_hom _
  have deg : R.IsHomogeneous 2 := (((ph 0).mul (vh 1)).sub ((ph 1).mul (vh 0))).map _
  let U : Chart (Alg k) 18 := ⟨[R],[]⟩
  have carrier : U.carrier={z | eval z R=0} := by ext;simp [U,Chart.carrier]
  refine ⟨U.carrier,Chart.complexity_carrier (b:=2) (by simp [U,Chart.bounded,deg.totalDegree_le]),
    Or.inr ⟨by decide,carrier ▸ affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=17) nR)⟩,?_⟩
  rintro z ⟨s,eq⟩
  rw [geomGrid,carrier,Set.mem_ofPred_eq,show eval (extendVec (algebraMap k (Alg k)) z) R=(algebraMap k (Alg k)) (eval z Q) from (map_eval _ _ _).symm]
  change f z=s • L (g z) at eq
  rw [value,eq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  rw [show s*L (g z) 0*L (g z) 1-s*L (g z) 1*L (g z) 0=0 by ring,map_zero]

theorem rankThree_factor_regularRows : ∃ (C : ℝ) (p₀ : ℕ),0≤C ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
    ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3),l≠0 →
    (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
    fitsFifth (fun z : Vec k (9+9) ↦ quadricRegularCentreScalarPiece F O ψ
      (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
      (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) C 21 := by
  obtain ⟨K,p,pos,bound⟩ := rankThree_factor_regular_sum
  refine ⟨2+K,p,by linarith,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh c ch model l L nl kill out ψ nt O
  obtain ⟨S,cx,dim,hit⟩ := rankThree_factor_regularSupport L (commonFactor_output_surjective B l nl L out)
  let rows : List (ℝ × ℕ) := [(9/2,0),(5,1)]
  let T (row : ℝ × ℕ) : Set (Vec (Alg k) (9+9)) := if row.2=0 then Set.univ else S
  refine ⟨rows,by simp [rows],?_,T,?_,?_⟩
  · intro a ha
    rcases (by simpa [rows] using ha : a=(9/2,0) ∨ a=(5,1)) with rfl|rfl <;> norm_num
  · intro a ha
    rcases (by simpa [rows] using ha : a=(9/2,0) ∨ a=(5,1)) with rfl|rfl
    · simp only [T,ite_true]
      let U : Chart (Alg k) 18 := ⟨[],[]⟩
      exact ⟨⟨by decide,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩,
        Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
    · exact ⟨by simpa [T] using cx,by simpa [T] using dim⟩
  · intro z
    let d : Vec k 6 := front (n:=3) (front (n:=9) z)
    let v : Vec k 6 := front (n:=3) (back (m:=9) z)
    let h : Vec k 3 := back (m:=6) (front (n:=9) z)
    let w : Vec k 3 := back (m:=6) (back (m:=9) z)
    let q := residueSize k
    have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos
    have est := bound k char F hom M sym rank B bh c ch model l L nl kill out ψ nt d v h w
    dsimp only at est
    by_cases sp : ∃ μ : k,h=μ • L v
    · refine ⟨(5,1),by simp [rows],?_,?_⟩
      · rw [show T (5,1)=S from by simp [T]]
        exact hit z sp
      rw [ite_eq_left sp] at est
      have cap : q^(9/2:ℝ)≤q^(5:ℝ) := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
      rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at cap
      change ‖quadricRegularCentreScalarPiece F O ψ d v h w‖≤(2+K)*q^(5:ℝ)
      rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      exact est.trans (by nlinarith)
    · refine ⟨(9/2,0),by simp [rows],by simp [T],?_⟩
      rw [ite_eq_right sp,add_zero] at est
      exact est.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pos.le) (Real.rpow_nonneg (by positivity) _))

theorem rankThree_factor_nonopposite (gauss : Claim.quadraticAndScalarSums) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k → 3<Fintype.card k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
    ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3),l≠0 →
    (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
    fitsFifth (fun z : Vec k (9+9) ↦ scalarPiece ψ F {x | back (m:=6) x∈O}
      (fun _ _ a r ↦ a*r*(a+r)≠0) (front (n:=9) z) (back (m:=9) z)) C b := by
  obtain ⟨T,p,tp,regular⟩ := rankThree_factor_regularRows
  obtain ⟨C,a,cp,zeroNormal⟩ := NineRegular.factorNormal_zeroCentreRows gauss
  obtain ⟨D,b,dp,zeroOff⟩ := NineRegular.factorOffNormal_zeroCentreRows
  refine ⟨max C D+T,max a b+21,p,add_nonneg (cp.trans (le_max_left ..)) tp,?_⟩
  intro k _ _ _ _ char size F hom eff M sym rank B bh outputRank c ch model l L nl kill out ψ nt O
  have center : fitsFifth (fun z : Vec k (9+9) ↦ quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ
    (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
    (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) (max C D) (max a b) := by
    by_cases off : ∃ z : Vec k 2,l (flagTailLift z)≠0
    · exact ((zeroOff k size F hom eff M sym B bh _ model l L off kill out ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)
    have same := factor_vanishes_only_on_normal l nl (fun z ↦ not_ne_iff.mp (fun nz ↦ off ⟨z,nz⟩))
    have openEq : O = {t : Vec k 3 | t 0≠0} := Set.ext fun t ↦ ⟨And.left,fun nt ↦ ⟨nt,(same t).not.mpr nt⟩⟩
    rw [openEq]
    have gated := ((zeroNormal k size F hom eff M sym B bh outputRank _ model l L same kill out ψ nt).enlarge (le_max_left a b)).monoConstant (le_max_left C D)
    apply gated.of_norm_le
    intro z
    let h := front (n:=9) z
    let w := back (m:=9) z
    let p : Vec k 3 := back (m:=6) h
    change ‖quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0≠0} ψ
      (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w)‖≤‖if p 0=0 then 0 else _‖
    by_cases py : p 0=0
    · rw [ite_eq_left py,quadricZeroCentre_standard_noNormalShift F ψ _ _ p _ py]
    · rw [ite_eq_right py]
  have normal := regular k char F hom M sym rank B bh c ch model l L nl kill out ψ nt
  apply (fitsFifth_add (cp.trans (le_max_left ..)) tp center normal).of_norm_le
  intro z
  let h := front (n:=9) z
  let w := back (m:=9) z
  have split := quadricCentre_original_partition F O ψ (front (n:=3) h) (front (n:=3) w) (back (m:=6) h) (back (m:=6) w)
  rw [show Fin.append (front (m:=6) (n:=3) h) (back (m:=6) (n:=3) h)=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd] at split
  exact le_of_eq (congrArg norm split)

end DimensionGrowth.QuadricRegularFactor
