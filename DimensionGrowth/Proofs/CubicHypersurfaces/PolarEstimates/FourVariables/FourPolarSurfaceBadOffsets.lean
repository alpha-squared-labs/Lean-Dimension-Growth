/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSurfaceZeroFrequency
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarOriginalWeight
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarOriginalWeight
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid

/-! A bad four-variable offset still has proper infinity with isolated
singularities. Its total centered mass on the entire residue field is O(q²).
The integral box embeds into this field for the specified large prime. -/

public noncomputable section
open MvPolynomial Module NumberField Filter
open scoped Classical SchwartzMap Topology
namespace DimensionGrowth

private theorem fourVariable_singleZeros {k : Type} [Field k] [Fintype k] (g : Poly k 4) (dg : g.totalDegree=3) :
    (({x : Vec k 4 | eval x g=0}.ncard:ℝ))≤12*residueSize k^3 := by
  have nz : g≠0 := fun h ↦ by simp [h] at dg
  have card := hypersurfaceGrid_card g nz (fun _ ↦ Finset.univ)
  have all : gridSet (fun _ : Fin 4 ↦ (Finset.univ:Finset k))=Set.univ := by ext x;simp [gridSet]
  rw [all,Set.inter_univ] at card
  have bound : {x : Vec k 4 | eval x g=0}.ncard≤12*(Fintype.card k)^3 := by
    apply card.trans
    calc
      _ ≤ ∑ i : Fin 4, 3*Fintype.card k^3 := Finset.sum_le_sum fun i _ ↦ by
        have d := (degreeOf_le_totalDegree g i).trans dg.le
        simpa only [Finset.card_univ,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ _),Fintype.card_fin] using
          Nat.mul_le_mul_right (Fintype.card k^3) d
      _ = _ := by simp;ring
  change _≤12*(Fintype.card k:ℝ)^3
  exact_mod_cast bound

theorem fourPolar_badSurface_residueMass (marmon : Claim.affineCompleteIntersection) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k], Fintype.card k=ringChar k → ∀ q f : Poly k 4,
      q.totalDegree=2 → f.totalDegree=3 →
      affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=2 →
      dimAtMost (singularCI ![atInfinity q,atInfinity f]) 1 →
      ∑ x : Vec k 4, ‖centered (f+q) Set.univ x*centered f Set.univ x‖≤C*residueSize k^2 := by
  obtain ⟨c,count⟩ := marmon 4 2 3 (by decide)
  refine ⟨max 0 c+26,by positivity,?_⟩
  intro k _ _ prime q f dq df dim sing
  let R := residueSize k
  let a := R⁻¹
  let u (g : Poly k 4) (x : Vec k 4) : ℝ := if eval x g=0 then 1 else 0
  let fs : Fin 2 → Poly k 4 := ![q,f]
  let S := {x : Vec k 4 | eval x q=0 ∧ eval x f=0}
  have top : (fun i ↦ atInfinity (fs i))=![atInfinity q,atInfinity f] := by funext i;fin_cases i <;> rfl
  have source := count k prime fs 0 (fun i ↦ by fin_cases i <;> simp [fs,dq,df]) (by
    change affineDim {x | ∀ i,eval x ((fun j ↦ atInfinity (fs j)) i)=0}=_
    rw [top];simpa [Fin.forall_fin_two] using dim) (by rw [top];simpa using sing) (by decide)
  have joint : |(S.ncard:ℝ)-R^2|≤c*R^2 := by
    norm_num [S,fs,Fin.forall_fin_two,R,Real.rpow_two] at source ⊢
    exact source
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ap : 0≤a := inv_nonneg.mpr rp.le
  have plus := (totalDegree_add_eq_left_of_totalDegree_lt (show q.totalDegree<f.totalDegree by omega)).trans df
  have one (g : Poly k 4) (x : Vec k 4) : ‖centered g Set.univ x‖≤u g x+a := by
    simp only [centered,Set.mem_univ,ite_true]
    refine (norm_sub_le ..).trans_eq ?_
    by_cases z : eval x g=0 <;> simp [u,z,a,R,residueSize]
  have product (x : Vec k 4) : ‖centered (f+q) Set.univ x*centered f Set.univ x‖ ≤
      (if x∈S then (1:ℝ) else 0)+a*u f x+a*u (f+q) x+a^2 := by
    rw [norm_mul]
    apply (mul_le_mul (one _ _) (one _ _) (norm_nonneg _) ((norm_nonneg _).trans (one _ _))).trans_eq
    have pair : u (f+q) x*u f x=(if x∈S then (1:ℝ) else 0) := by
      by_cases z : eval x f=0 <;> simp [u,S,z,map_add]
    rw [←pair];ring
  have sum (g : Poly k 4) : (∑ x,u g x)=({x : Vec k 4 | eval x g=0}.ncard:ℝ) := by
    let T := {x : Vec k 4 | eval x g=0}
    have eq : Finset.univ.filter (fun x ↦ eval x g=0)=(Set.toFinite T).toFinset := by ext;simp [T]
    simp only [u,Finset.sum_boole,eq]
    rw [Set.ncard_eq_toFinset_card T]
  have sj : (∑ x : Vec k 4,if x∈S then (1:ℝ) else 0)=(S.ncard:ℝ) := by
    have eq : Finset.univ.filter (fun x ↦ x∈S)=(Set.toFinite S).toFinset := by ext;simp [S]
    simp only [Finset.sum_boole,eq]
    rw [Set.ncard_eq_toFinset_card S]
  have pow : a*(12*R^3)=12*R^2 := by dsimp [a];field_simp
  have marginal (g : Poly k 4) (deg : g.totalDegree=3) : a*(∑ x,u g x)≤12*R^2 := by
    rw [sum,←pow];exact mul_le_mul_of_nonneg_left (fourVariable_singleZeros _ deg) ap
  have constant : (∑ _x : Vec k 4,a^2)=R^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_pi_const,nsmul_eq_mul,Nat.cast_pow]
    change R^4*a^2=R^2
    dsimp only [a];field_simp
  apply (Finset.sum_le_sum (fun x _ ↦ product x)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sj,constant]
  have upper := (le_abs_self _).trans joint
  have enlarge := mul_le_mul_of_nonneg_right (le_max_right 0 c) (sq_nonneg R)
  change _≤(max 0 c+26)*R^2
  linarith [marginal f df,marginal (f+q) plus]

/-- On an integral cutoff on which reduction is injective, the absolute
sum with any unit-modulus linear twist is at most the full residue mass. -/
theorem fourPolar_twistedSum_le_residueMass {K : Type} [Field K] [NumberField K] {m : ℕ}
    (J : Ideal (𝓞 K)) [J.IsMaximal] [Fintype (𝓞 K ⧸ J)]
    (w : Vec (𝓞 K) m → ℂ) (T : Finset (Vec (𝓞 K) m)) (support : Function.support w⊆T)
    (unit : ∀ x,‖w x‖≤1) (inj : Set.InjOn (fun x : Vec (𝓞 K) m ↦ (Ideal.Quotient.mk J) ∘ x) T) :
    letI := Ideal.Quotient.field J
    ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ) (g : Vec (𝓞 K ⧸ J) m → ℂ) (l : Vec (𝓞 K ⧸ J) m),
      let ρ := Ideal.Quotient.mk J
      ‖∑' x,w x*(g (ρ ∘ x)*ψ (dot l (ρ ∘ x)))‖≤ ∑ y,‖g y‖ := by
  let _ := Ideal.Quotient.field J
  intro ψ g l ρ
  let red (x : Vec (𝓞 K) m) := ρ ∘ x
  rw [tsum_eq_sum (s:=T) (fun x outside ↦ by rw [show w x=0 from not_ne_iff.mp (fun nw ↦ outside (support nw)),zero_mul])]
  calc
    _ ≤ ∑ x∈T, ‖w x*(g (red x)*ψ (dot l (red x)))‖ := norm_sum_le ..
    _ ≤ ∑ x∈T, ‖g (red x)‖ := Finset.sum_le_sum fun x _ ↦ by
      rw [norm_mul,norm_mul,AddChar.norm_apply,mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (unit _)
    _ = ∑ y∈T.image red, ‖g y‖ := by rw [Finset.sum_image (show Set.InjOn red T from inj)]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ norm_nonneg _)

/-- Each exceptional offset costs at most B^(12/5) at the specified prime.
The large prime is injective on the support of the original integral-basis weight. -/
theorem fourPolar_badSurface_originalSum (marmon : Claim.affineCompleteIntersection)
    (K : Type) [Field K] [NumberField K] (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z, w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1)
    (P : ℝ) (po : 1≤P) (cut : ∀ t>0, ∀ x : Vec (𝓞 K) 4, cutoffProduct b u t x≠0 →
      ∀ i,integralWidth (x i:K) (P*t^(finrank ℚ K))) :
    ∃ V ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (tp : 0<t), t^(finrank ℚ K)=B →
      ∀ (J : Ideal (𝓞 K)) (big : J∈primeDyad K (B^(6/5:ℝ))),
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)], Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
      ∀ q f : Poly (𝓞 K ⧸ J) 4, q.totalDegree=2 → f.totalDegree=3 →
        affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=2 →
        dimAtMost (singularCI ![atInfinity q,atInfinity f]) 1 →
        ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ) (h : Vec (𝓞 K) 4) (l : Vec (𝓞 K ⧸ J) 4),
        let ρ := Ideal.Quotient.mk J
        ‖∑' x,shiftProduct b w t tp h x*((centered (f+q) Set.univ (ρ ∘ x)*centered f Set.univ (ρ ∘ x))*
          ψ (dot l (ρ ∘ x)))‖≤V*B^(12/5:ℝ) := by
  obtain ⟨C,cp,mass⟩ := fourPolar_badSurface_residueMass marmon
  let R := (2:ℝ)^finrank ℚ K
  obtain ⟨B₀,large⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop
    (R*P)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨4*C,by positivity,B₀,?_⟩
  intro B high t tp vol J big
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ prime q f dq df dim sing ψ h l ρ
  obtain ⟨room,bo⟩ := large B high
  have bp := zero_lt_one.trans_le bo
  obtain ⟨T,box,_⟩ := cutoffGrid (K:=K) 4 bo po
  have values (x : Vec (𝓞 K) 4) := shiftProduct_endpoints b (fun z ↦ (hw z).1) t tp h x
  have support : Function.support (shiftProduct b w t tp h)⊆T := by
    intro x hx
    apply (box x).mpr
    rw [←vol]
    exact cut t tp x (fun z ↦ hx (by rw [values,z];simp))
  have unit (x : Vec (𝓞 K) 4) : ‖shiftProduct b w t tp h x‖≤1 := by
    obtain ⟨xp,xo⟩ := cutoffProduct_unit b (fun z ↦ (hw z).2) t x
    obtain ⟨yp,yo⟩ := cutoffProduct_unit b (fun z ↦ (hw z).2) t (x+h)
    rw [values,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg yp,abs_of_nonneg xp]
    exact (mul_le_of_le_one_left xp yo).trans xo
  have apart : R*(P*B)<(J.absNorm:ℝ) := calc
    _ = (R*P)*B := by ring
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right room bp
    _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
    _ ≤ _ := big.2.2.1
  have inj : Set.InjOn (fun x : Vec (𝓞 K) 4 ↦ ρ ∘ x) T := by
    intro x hx y hy same
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0 (mul_nonneg (zero_le_one.trans po) bp.le)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using apart)
    · exact ⟨Submodule.mem_top,(box _).mp hx i⟩
    · exact ⟨Submodule.mem_top,(box _).mp hy i⟩
    · exact congrFun same i
  let k := 𝓞 K ⧸ J
  have card : residueSize k=J.absNorm := by
    unfold residueSize
    rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  apply (fourPolar_twistedSum_le_residueMass J (shiftProduct b w t tp h) T support unit inj ψ
    (fun y ↦ centered (f+q) Set.univ y*centered f Set.univ y) l).trans
  apply (mass k prime q f dq df dim sing).trans
  calc
    _ ≤ C*(2*B^(6/5:ℝ))^2 := by rw [card];gcongr;exact big.2.2.2
    _ = (4*C)*B^(12/5:ℝ) := by
      rw [mul_pow,←Real.rpow_natCast (B^(6/5:ℝ)),←Real.rpow_mul bp.le]
      norm_num
      ring

end DimensionGrowth
