/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGraphModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarIntegerGraphs
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows

/-! Descent of simultaneous projective and infinity graph tests to the
original prime field. The same bounded integer matrix and its shear
control both endpoint equations. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- A simultaneous geometric graph test gives a bounded prime-field graph
and a geometric equation containing every exceptional offset. -/
theorem fourPolar_residueGraph_of_tests (isolated : Bool) (m s : ℕ)
    (tests : ∃ D d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k], D<ringChar k →
      ∀ (q f : Poly k (m+(s+1))) (Q F : Poly k ((m+(s+1))+1)),
        q.IsHomogeneous 2 → f.IsHomogeneous 3 → Q.IsHomogeneous 2 → F.IsHomogeneous 3 →
        dimAtMost (singularCone f) (s+1:ℕ) → dimAtMost (singularCI ![q,f]) (s+(if isolated then 2 else 1):ℕ) →
        dimAtMost (singularCI ![Q,F]) (s+(if isolated then 2 else 1):ℕ) → (isolated=true → dimAtMost (fourPolarCommonCritical Q F) (s+1:ℕ)) →
        ∃ u : Fin (m*(s+1)) → Fin (D+1),
          let U := fun j ↦ ((u j).val:k)
          let L := chartSectionMap finSumFinEquiv U
          let a := linearPullback L q
          let g := linearPullback L f
          a≠0 ∧ g≠0 ∧ singularCone g⊆{0} ∧
          affineDim {x | eval x a=0 ∧ eval x g=0}=↑(m-2) ∧ fourPolarGraphInfinity isolated a g ∧
          ∃ E : Poly k (s+1), E≠0 ∧ E.totalDegree≤d ∧ ∀ z,eval z E≠0 →
            let J := chartSectionMap (fourPolarProjectiveIndex m (s+1)) (polarGraphWithOffset U z)
            fourPolarGraphProjectiveCondition isolated (linearPullback J Q) (linearPullback J F)) :
    ∃ D d p : ℕ, ∀ (k : Type) [Field k], p<ringChar k →
    ∀ (F : Poly k (m+(s+1))) (h : Vec k (m+(s+1))), F.IsHomogeneous 3 →
    let v₀ := algebraMap k (Alg k) ∘ h
    dimAtMost (singularCone (geometric F)) (s+1:ℕ) →
    dimAtMost (polarInfinity (geometric F) v₀) (s+(if isolated then 2 else 1):ℕ) →
    dimAtMost (singularCI (midpoint (geometric F) v₀)) (s+(if isolated then 2 else 1):ℕ) →
    (isolated=true → eval v₀ (geometric F)≠0 ∨ gradientAt (geometric F) v₀≠0) →
    ∃ W : Matrix (Fin (s+1)) (Fin m) (Fin (D+1)),
      let L := (polarIntegerGraph k W).mulVecLin
      let G := linearPullback (polarGraphShear L) F
      let v := Fin.append (front h) (back h-L (front h))
      let f := freezeTrailing (0:Vec k (s+1)) G
      let q := freezeTrailing (0:Vec k (s+1)) (polar G v)
      f≠0 ∧ q≠0 ∧ singularCone (geometric f)⊆{0} ∧
      affineDim {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}=↑(m-2) ∧
      fourPolarGraphInfinity isolated (geometric q) (geometric f) ∧
      ∃ E : Poly (Alg k) (s+1), E≠0 ∧ E.totalDegree≤d ∧
      ∀ z : Vec k (s+1), eval (algebraMap _ _ ∘ z) E≠0 →
        fourPolarGraphProjectiveModel isolated {x | eval (Fin.append x z) G=0 ∧ eval (Fin.append x z+v) G=0} := by
  obtain ⟨D,d,select⟩ := tests
  refine ⟨D,d,max 3 D,?_⟩
  intro k _ large F h hom v₀ fs zs xs displacement
  let ι := algebraMap k (Alg k)
  let H := geometric F
  let Q := polar F h
  let R := fourPolarEndpointModel H v₀
  have char := (le_max_left 3 D).trans_lt large
  have nonzero (j : ℕ) (pos : 0<j) (small : j≤3) : (j:k)≠0 := fun zero ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k j).mp zero))
  let _ : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using ι.injective.ne (NeZero.ne (2:k))⟩
  let _ : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using ι.injective.ne (NeZero.ne (3:k))⟩
  have common (active : isolated=true) : dimAtMost (fourPolarCommonCritical (R 0) (R 1)) (s+1:ℕ) :=
    dimAtMost_of_affineDim_le _ ((fourPolar_endpointCommonCritical_dimension (hom.map _) v₀ (displacement active)).trans
      (affineDim_le_of_dimAtMost fs))
  have qh := cubicPolar_homogeneous hom h
  have qmap : polar H v₀=geometric Q := by
    simp only [Q,H,v₀,geometric,polar,smul_eq_C_mul,pderiv_map,Function.comp_apply,map_sum,map_mul,map_C]
  have pairs : ![R 0,R 1]=R := by funext i;fin_cases i <;> rfl
  change dimAtMost (singularCI ![polar H v₀,H]) _ at zs
  rw [qmap] at zs
  have xm := fourPolarEndpointModel_singular H v₀ xs
  have ch := ((le_max_right 3 D).trans_lt large).trans_eq (Algebra.ringChar_eq k (Alg k))
  obtain ⟨u,na,nf,clean,dim,reg,E,ne,de,good⟩ := select (Alg k) ch (geometric Q) H (R 0) (R 1)
    (qh.map _) (hom.map _) (fourPolarEndpointModel_homogeneous (hom.map _) v₀ 0)
    (fourPolarEndpointModel_homogeneous (hom.map _) v₀ 1) fs zs (by rw [pairs];exact xm) common
  let W := graphMatrix u
  let L := (polarIntegerGraph k W).mulVecLin
  let G := linearPullback (polarGraphShear L) F
  let v := Fin.append (front h) (back h-L (front h))
  let f := freezeTrailing (0:Vec k (s+1)) G
  let q := freezeTrailing (0:Vec k (s+1)) (polar G v)
  have hv : polarGraphShear L v=h := by
    rw [show v=Fin.append _ _ from rfl,polarGraphShear_append,sub_add_cancel]
    exact Fin.append_castAdd_natAdd
  have qeq : polar G v=linearPullback (polarGraphShear L) Q := by
    rw [show G=linearPullback _ _ from rfl,polar_linearPullback,hv]
  have boundaryF := integerGraph_geometricTop u F hom char
  have boundaryQ := integerGraph_geometricTop u Q qh (by omega)
  change geometric f=_ at boundaryF
  change geometric (freezeTrailing _ (linearPullback (polarGraphShear L) Q))=_ at boundaryQ
  rw [←qeq] at boundaryQ
  change geometric q=_ at boundaryQ
  rw [←boundaryF] at nf clean dim reg
  rw [←boundaryQ] at na dim reg
  refine ⟨W,fun zero ↦ nf ((congrArg (MvPolynomial.map ι) (show f=0 from zero)).trans (map_zero _)),
    fun zero ↦ na ((congrArg (MvPolynomial.map ι) (show q=0 from zero)).trans (map_zero _)),clean,dim,reg,E,ne,de,?_⟩
  intro z outside
  let e := fourPolarProjectiveIndex m (s+1)
  let U (j) := ((u j).val:k)
  let V (j) := ((u j).val:Alg k)
  let J := chartSectionMap e (polarGraphWithOffset U z)
  let J' := chartSectionMap e (polarGraphWithOffset V (ι ∘ z))
  let S (i : Fin 2) := linearPullback J (fourPolarEndpointModel F h i)
  have entries : ι ∘ polarGraphWithOffset U z = polarGraphWithOffset V (ι ∘ z) := by
    funext j
    obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective j
    cases i using Fin.lastCases with
    | last => rw [Function.comp_apply,(polarGraphWithOffset_entries ..).2,(polarGraphWithOffset_entries ..).2];rfl
    | cast i => rw [Function.comp_apply,(polarGraphWithOffset_entries ..).1,(polarGraphWithOffset_entries ..).1];exact map_natCast ..
  have eq (i) : geometric (S i)=linearPullback J' (R i) := by
    change map ι (linearPullback J (fourPolarEndpointModel F h i))=_
    rw [show J=chartSectionMap _ _ from rfl,fourPolar_projectiveGraphMap,entries,fourPolarEndpointModel_map]
    rfl
  have mtx (x : Vec k m) : x ᵥ* entryMatrix U=L x := by
    funext i
    simp [U,L,W,entryMatrix,graphMatrix,polarIntegerGraph,Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm]
  have graph (x : Vec k m) : J (Fin.snoc x 1)=Fin.snoc (Fin.append x (z+L x)) 1 := by
    rw [show J=chartSectionMap _ _ from rfl,fourPolar_projectiveGraphValue,one_smul,mtx]
  have deg (i) := homogeneous_linearPullback J (fourPolarEndpointModel_homogeneous hom h i)
  refine ⟨S 0,S 1,deg 0,deg 1,by rw [eq,eq];exact good (ι ∘ z) outside,?_⟩
  intro x
  change (eval (Fin.snoc x 1) (linearPullback J _) = 0 ∧ eval (Fin.snoc x 1) (linearPullback J _) = 0) ↔
    (eval (Fin.append x z) (linearPullback (polarGraphShear L) F)=0 ∧ eval (Fin.append x z+v) (linearPullback (polarGraphShear L) F)=0)
  simp only [eval_linearPullback,graph,fourPolarEndpointModel_zeros hom h,polarGraphShear_append,
    map_add (polarGraphShear L),hv]

end DimensionGrowth
