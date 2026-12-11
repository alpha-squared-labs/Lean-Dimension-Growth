/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionCertificate
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePhysicalKernel
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarDisplacementStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeNonvertex
import DimensionGrowth.Proofs.ExponentialSums.Differencing.OrdinaryMaskedCorrelation
import all DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation

/-! Ordinary opposite-scalar rows require the ambient rank stratum. The
full even row also requires F(h)=0. Keeping this extra condition supplies
the missing displacement codimension at Hessian rank two. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

private def polarRankSet {k : Type} [Field k] {n : ℕ} (F : Poly k n) (m : ℕ) (full : Bool) :=
  {h | (full=true → eval h F=0) ∧ (hessian F h).rank=m}

private theorem polarRankSet_complexity (n m : ℕ) :
    ∃ c, ∀ (k : Type) [Field k] (F : Poly k n), F.IsHomogeneous 3 →
      ∀ full, complexity (polarRankSet F m full) c := by
  obtain ⟨a,lo⟩ := hessianRankLt_complexity n m
  obtain ⟨b,hi⟩ := hessianRankLt_complexity n (m+1)
  obtain ⟨c,off⟩ := constructibleComplement_bound n a
  let t := b+c+b*c
  refine ⟨n+3+1+t+(n+3+1)*t,?_⟩
  intro k _ F hom full
  let P := if full then F else 0
  let U : Chart k n := ⟨[P],[]⟩
  have bounded : U.bounded 3 := by
    refine ⟨by simp [U],?_⟩
    intro g hg
    obtain rfl : g=P := by simpa [U] using hg
    cases full <;> simp [P,hom.totalDegree_le]
  have rank := (hi k F hom).inter (off k _ (lo k F hom))
  have eq : polarRankSet F m full=U.carrier ∩
      ({h | (hessian F h).rank<m+1} ∩ {h | (hessian F h).rank<m}ᶜ) := by
    ext h
    have num : (hessian F h).rank=m ↔ (hessian F h).rank<m+1 ∧ ¬(hessian F h).rank<m := by omega
    cases full <;> simp [polarRankSet,U,P,Chart.carrier,num]
  exact eq ▸ (Chart.complexity_carrier bounded).inter rank

private def polarRankCost (m : ℕ) (full : Bool) := if full then 7-m else 6-m

private def polarOppositeRow (n m : ℕ) (full : Bool) : ℝ × ℕ :=
  (if full then (n:ℝ)-m/2-1 else (n:ℝ)-m/2-3/2,polarRankCost m full+(n-m)+(if full then 1 else 0))

private theorem polarOppositeRow_budget {n m : ℕ} (hn : m≤n) (hm : 0<m) (full : Bool) (par : full=true → Even m) :
    6*(polarOppositeRow n m full).1-(polarOppositeRow n m full).2≤5*(n:ℝ)-16 := by
  cases full with
  | false =>
    have enough : (7:ℝ)≤((6-m:ℕ):ℝ)+2*(m:ℝ) := by exact_mod_cast (show 7≤6-m+2*m by omega)
    simp only [polarOppositeRow,polarRankCost,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.cast_add,Nat.cast_sub hn]
    linarith
  | true =>
    obtain ⟨k,hk⟩ := par rfl
    have enough : (9:ℝ)≤((7-m:ℕ):ℝ)+2*(m:ℝ) := by exact_mod_cast (show 9≤7-m+2*m by omega)
    simp only [polarOppositeRow,polarRankCost,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn]
    linarith

/-- The full finite opposite Fourier kernel on every nonzero Hessian rank.
The only extra condition in the even row is the original cubic equation
on the displacement. Vertices are assigned zero. -/
theorem polarOpposite_fitsFifth (gauss : Claim.quadraticAndScalarSums) (n : ℕ) (large : 9≤n) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k n) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → ψ≠1 → ringChar k≠2 →
      (∀ m : Fin (n+1), 0<m.val → ∀ full : Bool,
        codimAtLeast {h | (full=true → eval h (geometric F)=0) ∧ (hessian (geometric F) h).rank≤m.val}
          (if full then 7-m.val else 6-m.val)) →
      fitsFifth (fun z : Vec k (n+n) ↦ if (hessian F (front z)).rank=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  choose B base using fun m : Fin (n+1) ↦ polarRankSet_complexity n m.val
  choose C joint using fun m : Fin (n+1) ↦ oppositeFrequencyLocus_complexity n (B m)
  let D := n+n+1+∑ m,C m
  let I := Option (RankRow n)
  refine ⟨(n+n)+Fintype.card I*((n+n)+D)+Fintype.card I,?_⟩
  intro k _ _ _ _ F ψ hom nt odd ranks
  let φ := algebraMap k (Alg k)
  let G := geometric F
  have homG : G.IsHomogeneous 3 := hom.map _
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let row : I → ℝ × ℕ
    | none => (0,0)
    | some a => polarOppositeRow n a.val.1 a.val.2
  let U : I → Set (Vec (Alg k) (n+n))
    | none => Set.univ
    | some a => oppositeFrequencyLocus G (polarRankSet G a.val.1 a.val.2) a.val.2
  let V (z : Vec k (n+n)) := if (hessian F (front z)).rank=0 then 0 else
    scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)
  change fitsFifth V 2 _
  apply fitsFifth_of_finiteSupports row U V 2 (b:=D)
  · rintro (_|a)
    · simp only [row,Nat.cast_zero,mul_zero,sub_zero]
      have := (show (9:ℝ)≤n by exact_mod_cast large)
      linarith
    · exact polarOppositeRow_budget (Nat.le_of_lt_succ a.val.1.isLt) a.property.1 _ a.property.2
  · rintro (_|a)
    · exact Nat.zero_le _
    · have cap : polarRankCost a.val.1 a.val.2 ≤ 7 := by unfold polarRankCost;split <;> omega
      change polarRankCost a.val.1 a.val.2+(n-a.val.1.val)+(if a.val.2 then 1 else 0) ≤ n+n
      split <;> omega
  · rintro (_|a)
    · let Z : Chart (Alg k) (n+n) := ⟨[],[]⟩
      have h : complexity (Set.univ : Set (Vec (Alg k) (n+n))) (n+n+1) :=
        ⟨by omega,[Z],by simp,by simp [Z,Chart.bounded],by simp [Z,Chart.carrier]⟩
      exact h.enlarge (Nat.le_add_right ..)
    · exact (joint a.val.1 (Alg k) G _ a.val.2 homG (base a.val.1 (Alg k) G homG a.val.2)).enlarge
        ((Finset.single_le_sum (f:=C) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a.val.1)).trans (Nat.le_add_left ..))
  · rintro (_|a)
    · exact Or.inr ⟨Nat.zero_le _,by simp [row,U,affineDim_univ]⟩
    · apply oppositeFrequencyLocus_codim G homG (polarRankSet G a.val.1 a.val.2) a.property.1 (fun _ hx ↦ hx.2)
        (base a.val.1 (Alg k) G homG a.val.2) _ a.val.2
      have sub : polarRankSet G a.val.1 a.val.2 ⊆
          {h | (a.val.2=true → eval h G=0) ∧ (hessian G h).rank≤a.val.1.val} := fun _ h ↦ ⟨h.1,h.2.le⟩
      rcases ranks _ a.property.1 a.val.2 with empty|⟨fit,small⟩
      · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
      · exact Or.inr ⟨fit,(affineDim_mono sub).trans small⟩
  · intro z
    have erased (hz : V z=0) : ∃ i,geomGrid (U i) z ∧ ‖V z‖≤2*residueSize k^(row i).1 :=
      ⟨none,Set.mem_univ _,by rw [hz];simp [row]⟩
    let h : Vec k n := front z
    let l : Vec k n := back z
    let A := hessian F h
    by_cases zero : A.rank=0
    · exact erased (ite_eq_left zero)
    have val : V z=scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) h l := ite_eq_right zero
    obtain ⟨van,bounds⟩ := oppositeCubic_originalBounds gauss ψ nt odd hom h l
    by_cases compatible : l∈A.mulVecLin.range
    swap
    · exact erased (val.trans (van compatible))
    obtain ⟨u,pre⟩ := compatible
    let m : Fin (n+1) := ⟨A.rank,Nat.lt_succ_of_le A.rank_le_width⟩
    have pos : 0<m.val := Nat.pos_of_ne_zero zero
    have mapped : hessian G (extendVec φ h)=A.map φ := mappedHessian φ F h
    have rank : (hessian G (extendVec φ h)).rank=m.val := mapped ▸ mappedMatrix_rank φ A
    have rangeEq : (A.map φ) *ᵥ extendVec φ u=extendVec φ l := by
      change (A.map φ) *ᵥ (φ ∘ u)=φ ∘ l
      exact funext fun i ↦ (φ.map_mulVec A u i).symm.trans (congrArg φ (congrFun pre i))
    have on (full : Bool) (par : full=true → Even m.val) (cut : full=true → eval h F=0) (level : full=true → quad A u=0) :
        geomGrid (U (some ⟨(m,full),pos,par⟩)) z := by
      have basePoint : extendVec φ h∈polarRankSet G m.val full := by
        refine ⟨fun yes ↦ ?_,rank⟩
        change eval (φ ∘ h) (map φ F)=0
        rw [←MvPolynomial.map_eval,cut yes,map_zero]
      refine ⟨basePoint,extendVec φ u,show hessian G (extendVec φ h) *ᵥ extendVec φ u=extendVec φ l from mapped ▸ rangeEq,?_⟩
      intro yes
      change quad (hessian G (extendVec φ h)) (extendVec φ u)=0
      rw [mapped,mappedQuad,level yes,map_zero]
    obtain ⟨ordinary,exceptional⟩ := bounds u pre
    by_cases test : eval h F≠0 ∨ quad A u≠0 ∨ Odd m.val
    · exact ⟨some ⟨(m,false),pos,by simp⟩,on false (by simp) (by simp) (by simp),val ▸ ordinary test⟩
    push Not at test
    obtain ⟨cut,dual,even⟩ := test
    have parity : Even m.val := by simpa using even
    refine ⟨some ⟨(m,true),pos,fun _ ↦ parity⟩,on true (fun _ ↦ parity) (fun _ ↦ cut) (fun _ ↦ dual),?_⟩
    let q := residueSize k
    have qp : 0<q := by dsimp [q,residueSize];positivity
    rw [val,exceptional cut dual parity]
    change q^((n:ℝ)-m.val/2-2)*(q-1) ≤ 2*q^((n:ℝ)-m.val/2-1)
    calc
      _ ≤ q^((n:ℝ)-m.val/2-2)*q := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg qp.le _)
      _ = q^((n:ℝ)-m.val/2-1) := by rw [←Real.rpow_add_one qp.ne'];congr 1;ring
      _ ≤ _ := by linarith [Real.rpow_nonneg qp.le ((n:ℝ)-m.val/2-1)]

/-- The two rank bases yield an actual normalized opposite-scalar sum in
the height box. Its original shifts may form any subset outside the reduced
vertex. A bounded integral test preserves the cut F(h)=0 at this prime. -/
theorem polarOpposite_originalAverage (gauss : Claim.quadraticAndScalarSums) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (s : ℕ) (large : 9≤6+s)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (A : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ E : ℕ, ∃ B₀ : ℝ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) (6+s),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) T) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^E ∧
        ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
        let L := B^(1/5:ℝ)
        ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I → z∉J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → 3<ringChar (𝓞 K ⧸ J) →
        let red := Ideal.Quotient.mk J
        let G := map red F
        affineDim (singularCone (geometric (map (algebraMap (𝓞 K) K) F)))≤s →
        singularCone (geometric (freezeTrailing (0:Vec (𝓞 K ⧸ J) s) G))⊆{0} →
        ∀ D : Finset (Vec (𝓞 K) (6+s)), (∀ h∈D,h∈shiftPool (K:=K) (6+s) I (A*B) ∧ polar G (red ∘ h)≠0) →
        (∑ h∈D,‖∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel G (red ∘ h) (red ∘ x):ℂ)‖)/L^(6+s)
          ≤C*B^(((6+s:ℕ):ℝ)-16/5) := by
  let n := 6+s
  let M := max 2 A
  obtain ⟨a,rows⟩ := polarOpposite_fitsFifth gauss n large
  obtain ⟨C,cp,estimate⟩ := fifthScaleKernelAverage budget K n a b w M ((by norm_num : (1:ℝ)≤2).trans (le_max_left ..))
  obtain ⟨E,cert⟩ := polarDisplacement_reductionCertificate K n
  refine ⟨C,cp,E,max 2 ((2:ℝ)^finrank ℚ K*M+1),?_⟩
  intro T two F hom coeff
  obtain ⟨z,nz,size,keep⟩ := cert T two F hom.totalDegree_le coeff
  refine ⟨z,nz,size,?_⟩
  intro B high t ht vol L I J sm big ne good
  let : I.IsMaximal := sm.2.1.isMaximal sm.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nt char red G dim smooth D inside
  let k := 𝓞 K ⧸ J
  have base (j : ℕ) (pos : 0<j) (small : j≤3) : (j:k)≠0 := fun eq ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k j).mp eq))
  let : NeZero (2:k) := ⟨by simpa using base 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using base 3 (by decide) (by decide)⟩
  have twoG : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))
  have threeG : (3:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))
  have gh : G.IsHomogeneous 3 := hom.map _
  let f := geometric (map (algebraMap (𝓞 K) K) F)
  have fh : f.IsHomogeneous 3 := (hom.map _).map _
  have held := (keep k red (fun h ↦ good (Ideal.Quotient.eq_zero_iff_mem.mp h))).1
  have tab := rows k G ψ gh nt (by change ringChar (𝓞 K ⧸ J)≠2;omega) (fun m pos full ↦ by
    cases full with
    | false => simpa using smoothBlock_hessianCodim (m:=6) (by decide) G gh smooth twoG threeG m.val
    | true =>
      have cut := cubicHessianOnZero_codim (F:=f) (c:=5) fh dim (by omega) m.val pos
      have ex := held m true
      refine Or.inr ⟨by dsimp [n];omega,ex.le.trans ?_⟩
      simp only [true_implies] at *
      rcases cut with empty|⟨_,cap⟩
      · exact affineDim_le_of_dimAtMost (Or.inl empty)
      · exact cap)
  let V (z : Vec k (n+n)) := if (hessian G (front z)).rank=0 then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)
  let g (h x : Vec k n) := (oppositePhysicalKernel G h x:ℂ)
  obtain ⟨low,hi,up,room⟩ := dyadicWindows high I J sm big
  have hb : 2≤B := (le_max_left ..).trans high
  have box (h) (hh : h∈D) (i) : h i∈I ∧ integralWidth (h i:K) (M*B) := by
    have data := (inside h hh).1
    exact ⟨data.1 i,data.2.1 i,fun v ↦ (data.2.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))⟩
  have transformed (h) (hh : h∈D) (l) :
      ‖singleFT ψ (g (red ∘ h)) l‖≤‖V (Fin.append (red ∘ h) l)‖ := by
    let v := red ∘ h
    have rank : (hessian G v).rank≠0 := fun zero ↦ (inside h hh).2 ((cubicHessianRank_zero_iff_vertex G gh v).mp zero)
    have first : front (Fin.append v l)=v := funext (Fin.append_left v l)
    have last : back (Fin.append v l)=l := funext (Fin.append_right v l)
    change ‖singleFT ψ (g v) l‖≤‖V (Fin.append v l)‖
    simp only [V,first,last,rank,ite_false]
    apply le_of_eq
    apply congrArg norm
    simpa only [g,appendMask,Set.mem_univ,and_self,ite_true] using (scalarPiece_opposite_physical ψ nt G Set.univ v l).symm
  exact estimate B t ht hb vol I J big.1 sm.1 (Ideal.isCoprime_of_isMaximal ne.symm)
    low hi up room ψ nt D box g V (tab.monoConstant (le_max_left ..)) transformed

end DimensionGrowth
