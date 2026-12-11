/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineCentreCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! Constructible supports of the actual masked base-plane contribution
in the `Claim.descendedSingularPlane` twenty-coordinate Poisson estimate. Extending the five
equations controlling the two frequency blocks preserves their rank. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem baseLineRayGraph_supports :
    ∃ b, ∀ (K : Type) [Field K] [IsAlgClosed K] (p : Vec K 4) (L : Vec K 10 →ₗ[K] Vec K 5)
      (P : Fin 5 → Poly K 1), Function.Surjective L → (∀ i,(P i).totalDegree≤3) →
      ∃ V W : Set (Vec K 20), complexity V b ∧ complexity W b ∧ codimAtLeast V 9 ∧ codimAtLeast W 14 ∧
      ∀ (a : K) (u : Vec K 10),Fin.append (Fin.append (a • p) (0 : Vec K 6)) u∈V ∧
        (a≠0 → a • L u=(fun i ↦ eval ![a] (P i)) → Fin.append (Fin.append (a • p) (0 : Vec K 6)) u∈W) := by
  obtain ⟨b,images⟩ := parametrizedImage_complexity 11 0 20 18 1
  refine ⟨b,?_⟩
  intro K _ _ p L P onto deg
  let h : Vec K 11 →ₗ[K] Vec K 10 := LinearMap.funLeft K K (Fin.castAdd 1)
  let a : Module.Dual K (Vec K 11) := LinearMap.proj ((0:Fin 1).natAdd 10)
  let pv := (splitEndpointCoordinates K 4 6).symm.toLinearMap.comp
    ((a.smulRight p).prod (0 : Vec K 11 →ₗ[K] Vec K 6))
  let J := (splitEndpointCoordinates K 10 10).symm.toLinearMap.comp (pv.prod h)
  let F (i : Fin 20) : Poly K (11+0) := functionalPolynomial ((LinearMap.proj i).comp J)
  have linear (i) : (F i).totalDegree≤1 := (functionalPolynomial_hom _).totalDegree_le
  let graph := baseLineFrequencyGraph L P
  let V := parametrizedImage (Set.univ : Set (Vec K 11)) F
  let W := parametrizedImage graph F
  let whole : Chart K 11 := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec K 11)) 18 :=
    ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  have vd : affineDim V≤11 := (parametrizedImage_dimension Set.univ F).trans (by rw [affineDim_univ];norm_num)
  have wd : affineDim W≤(6:ℕ) := (parametrizedImage_dimension graph F).trans (by
    simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (baseLineFrequencyGraph_dimension L onto P deg))
  refine ⟨V,W,images K _ _ cx linear,images K _ _ (baseLineFrequencyGraph_complexity L P deg) linear,
    Or.inr ⟨by decide,vd⟩,Or.inr ⟨by decide,wd⟩,?_⟩
  intro t u
  let z := Fin.append u (![t] : Vec K 1)
  have tail : (back z : Vec K 1)=![t] := funext fun _ ↦ Fin.append_right ..
  have head : (front z : Vec K 10)=u := funext fun _ ↦ Fin.append_left ..
  have value : J z=Fin.append (Fin.append (t • p) (0:Vec K 6)) u := by
    change Fin.append (Fin.append ((back (m:=10) (n:=1) z 0 : K) • p) (0 : Vec K 6)) (front z : Vec K 10)=Fin.append (Fin.append (t • p) (0:Vec K 6)) u
    rw [tail,head];rfl
  have put (S : Set (Vec K 11)) (hz : z∈S) : Fin.append (Fin.append (t • p) (0:Vec K 6)) u∈parametrizedImage S F := by
    refine ⟨z,hz,0,?_⟩
    have noFree : Fin.append z (0 : Vec K 0)=z := funext fun i ↦ Fin.append_left ..
    funext i
    rw [noFree,show eval z (F i)=J z i from eval_functionalPolynomial _ _,value]
  refine ⟨put _ (Set.mem_univ _),fun nz eq ↦ put graph ?_⟩
  change (back (m:=10) (n:=1) z 0 : K)≠0 ∧ (back (m:=10) (n:=1) z 0 : K) • L (front z)=_
  rw [tail,head]
  exact ⟨nz,eq⟩

private theorem extendCentreAppend {k E : Type} [Field k] [Field E] (φ : k →+* E) {n m : ℕ}
    (u : Vec k n) (v : Vec k m) : extendVec φ (Fin.append u v)=Fin.append (extendVec φ u) (extendVec φ v) := by
  funext i
  cases i using Fin.addCases <;> simp [extendVec]

@[expose] def baseLineCentreRow : Fin 3 → ℝ × ℕ := ![(0,0),(7,9),(8,14)]

@[expose] def baseLineCentreTable := finiteSupportTable baseLineCentreRow

theorem baseLineCentreTable_fifth : ∀ a∈baseLineCentreTable,6*a.1-a.2≤34 := by
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem baseLineCentreRow a).mp ha
  fin_cases i <;> norm_num [baseLineCentreRow]

/-- Rows (7,9) and (8,14) of `Claim.descendedSingularPlane` for the base-plane centre of an
off-plane base displacement. They are valid on the original grid,
with a common complexity bound and amplitude constant 4. -/
theorem baseLineCentreCorrelation_fixedRows :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k], 2<Fintype.card k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4), finrank k A.ker=1 → G.IsHomogeneous 3 →
        (∀ a x,eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G) →
        ∀ p₀ : Vec k 4, (p₀ 0≠0 ∨ p₀ 1≠0) → A (baseLineQuadraticValue p₀)=0 →
        rows (fun s : Vec k (10+10) ↦ baseLineCentreCorrelation ψ F e A (front s) (back s)) baseLineCentreTable b 4 := by
  obtain ⟨b,graphs⟩ := baseLineRayGraph_supports
  let D := 21+b
  refine ⟨20+Fintype.card (Fin 3)*(20+D)+Fintype.card (Fin 3),?_⟩
  intro k _ _ _ big ψ nt F e A G one hom form p₀ off base
  let K := Alg k
  let φ := algebraMap k K
  have few : ({0,1} : Finset k).card < (Finset.univ : Finset k).card := by simpa using big
  obtain ⟨ρ,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  obtain ⟨L,P,onto,degree,tests⟩ := baseLineRay_frequencyTests A one G hom p₀ off base ρ
    (fun z ↦ out (by simp [z])) (fun o ↦ out (by simp [o]))
  let M := (L.toMatrix'.map φ).mulVecLin
  let J := normalPair_twistFrame e
  let U := (J.toLinearMap.toMatrix'.map φ).mulVecLin
  have surM : Function.Surjective M := geometricQuotient_surjective L onto
  have surU : Function.Surjective U := geometricQuotient_surjective J.toLinearMap J.surjective
  obtain ⟨V,W,cv,cw,dv,dw,cover⟩ := graphs K (extendVec φ p₀) M (fun i ↦ map φ (P i)) surM (fun i ↦ by
    simpa only [totalDegree,support_map_of_injective (P i) φ.injective] using degree i)
  let S : Fin 3 → Set (Vec K 20) := ![Set.univ,U ⁻¹' V,U ⁻¹' W]
  let row := baseLineCentreRow
  apply rows_of_finiteSupports (n:=10) (b:=D) row S _ 4
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · let whole : Chart K 20 := ⟨[],[]⟩
      exact ⟨by dsimp [D];omega,[whole],by simp [D];omega,by simp [whole,Chart.bounded],by simp [S,whole,Chart.carrier]⟩
    · exact (complexity_linearPullback U cv).enlarge (by dsimp [D];omega)
    · exact (complexity_linearPullback U cw).enlarge (by dsimp [D];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [row,baseLineCentreRow,S,affineDim_univ]⟩
    · exact codimAtLeast_surjectivePreimage U surU dv
    · exact codimAtLeast_surjectivePreimage U surU dw
  · intro s
    let h := front (n:=10) s
    let l := back (m:=10) s
    let p := (e h).2
    let v := normalCovector e l
    let c := (e h).1
    let w := tangentCovector e l
    let u := Fin.append c w
    have frame : J s=Fin.append (Fin.append p v) u := normalPair_twistFrame_apply e s
    have lift (a : k) (pa : a • p₀=p) (van : v=0) :
        U (extendVec φ s)=Fin.append (Fin.append ((φ a) • extendVec φ p₀) 0) (extendVec φ u) := by
      change (J.toLinearMap.toMatrix'.map φ).mulVecLin (extendVec φ s)=_
      rw [geometricQuotient_extendVec,show J.toLinearMap s=Fin.append (Fin.append p v) u from frame,
        extendCentreAppend,extendCentreAppend,←pa,van]
      congr 2
      · funext i
        exact φ.map_mul a (p₀ i)
      · funext i
        exact φ.map_zero
    rcases baseLineCentreCorrelation_rows ψ nt F e A one G hom form p₀ off base s with zero | ordinary | special
    · exact ⟨0,Set.mem_univ _,by simp [row,baseLineCentreRow,zero]⟩
    · obtain ⟨ray,van,cap⟩ := ordinary
      obtain ⟨a,pa⟩ := Submodule.mem_span_singleton.mp ray
      have mem : U (extendVec φ s)∈V := (lift a pa van) ▸ (cover (φ a) (extendVec φ u)).1
      exact ⟨1,mem,by simpa [row,baseLineCentreRow] using cap⟩
    · obtain ⟨joint,cap⟩ := special
      change J s∈baseLineJointExceptional G A p₀ at joint
      rw [frame] at joint
      have test := (baseLineJointExceptional_iff A G p₀ one off base p v c w).mp joint
      obtain ⟨np,killed,van,zero,z₂,z₃,orth⟩ := test
      have ray := ((baseLineQuotient_zeroFibre A one p₀ off base p).mp killed).resolve_left
        (fun z ↦ np.elim (· z.1) (· z.2))
      obtain ⟨a,pa⟩ := Submodule.mem_span_singleton.mp ray
      have nz : a≠0 := fun eq ↦ np.elim (fun h ↦ h (by simp [←pa,eq])) (fun h ↦ h (by simp [←pa,eq]))
      have eq := tests a c w nz (pa ▸ zero) z₂ z₃ (pa ▸ orth)
      have transported : (φ a) • M (extendVec φ u)=(fun i ↦ eval ![φ a] (map φ (P i))) := by
        rw [show M (extendVec φ u)=extendVec φ (L u) from geometricQuotient_extendVec L u]
        funext i
        change φ a*φ (L u i)=_
        rw [←map_mul,show a*L u i = eval ![a] (P i) from congrFun eq i,MvPolynomial.map_eval]
        rw [show φ ∘ ![a] = ![φ a] from by funext j;fin_cases j; rfl]
      have mem : U (extendVec φ s)∈W :=
        (lift a pa van) ▸ (cover (φ a) (extendVec φ u)).2 ((map_ne_zero φ).mpr nz) transported
      exact ⟨2,mem,by simpa [row,baseLineCentreRow] using cap.trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤4))⟩

theorem baseLineCentreCorrelation_fitsFifth :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k], 2<Fintype.card k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4), finrank k A.ker=1 → G.IsHomogeneous 3 →
        (∀ a x,eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G) →
        ∀ p₀ : Vec k 4, (p₀ 0≠0 ∨ p₀ 1≠0) → A (baseLineQuadraticValue p₀)=0 →
        fitsFifth (fun s : Vec k (10+10) ↦ baseLineCentreCorrelation ψ F e A (front s) (back s)) 4 b := by
  obtain ⟨b,estimate⟩ := baseLineCentreCorrelation_fixedRows
  refine ⟨b+3,?_⟩
  intro k _ _ _ big ψ nt F e A G one hom form p off base
  obtain ⟨S,cs,cover⟩ := estimate k big ψ nt F e A G one hom form p off base
  exact ⟨baseLineCentreTable,by simp [baseLineCentreTable,finiteSupportTable],fun i hi ↦
    (baseLineCentreTable_fifth i hi).trans_eq (by norm_num),S,fun i hi ↦ ⟨(cs i hi).1.enlarge (by omega),(cs i hi).2⟩,cover⟩

/-- Uniformly for every split base-line model and every finite field.
If the off-plane base point or an admissible scalar ratio is absent,
the entire original masked contribution vanishes. -/
theorem baseLineCentreCorrelation_allFields :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k]
      (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
        (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4), finrank k A.ker=1 → G.IsHomogeneous 3 →
        (∀ a x,eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G) →
        fitsFifth (fun s : Vec k (10+10) ↦ baseLineCentreCorrelation ψ F e A (front s) (back s)) 4 b := by
  obtain ⟨b,exception⟩ := baseLineCentreCorrelation_fitsFifth
  refine ⟨b+21,?_⟩
  intro k _ _ _ ψ nt F e A G one hom form
  by_cases active : 2<Fintype.card k ∧ ∃ p : Vec k 4,(p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0
  · obtain ⟨big,p,off,base⟩ := active
    obtain ⟨T,len,budget,S,cs,cap⟩ := exception k big ψ nt F e A G one hom form p off base
    exact ⟨T,by omega,budget,S,fun a ha ↦ ⟨(cs a ha).1.enlarge (by omega),(cs a ha).2⟩,cap⟩
  have impossible (p x : Vec k 4) (b r : k) :
      ¬((p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧ (x,b,r)∈baseLineCentreGrid A p) := by
    rintro ⟨off,base,grid⟩
    have reg := (Finset.mem_filter.mp grid).2.1
    obtain ⟨nz,no,_,_,_,_⟩ := baseLine_originalEndpointPhase A G p base 0 0 b r reg 0
    let ρ := r/(b+r)
    have three : ({ρ,0,1} : Finset k).card=3 := by simp [ρ,nz,no]
    have big := Finset.card_le_univ ({ρ,0,1} : Finset k)
    exact active ⟨by omega,p,off,base⟩
  let whole : Chart (Alg k) 20 := ⟨[],[]⟩
  refine ⟨[(0,0)],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro a h
    simp only [List.mem_singleton] at h
    subst a
    norm_num
  · intro a h
    simp only [List.mem_singleton] at h
    subst a
    exact ⟨⟨by omega,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩,
      Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
  · intro s
    refine ⟨(0,0),by simp,Set.mem_univ _,?_⟩
    simp [baseLineCentreCorrelation,scalarPiece,phaseSum,impossible]

end DimensionGrowth
