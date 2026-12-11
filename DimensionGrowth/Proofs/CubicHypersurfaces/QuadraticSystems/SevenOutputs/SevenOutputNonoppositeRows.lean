/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputSingleLineDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentreRows
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitZeroCentreRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointZeroSubspace
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The descended base plane and the ordinary scalar sum use the same
coordinates and both original endpoint masks. Free-coordinate orthogonality
identifies the zero of the translated output with the scalar frequency test. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The geometric base line of a rational quadratic system has a rational
two-by-two adapted frame over any perfect ground field. -/
theorem singleLine_groundBaseFrame {k : Type} [Field k] [IsGalois k (Alg k)] {f : ℕ}
    (H : NormalForms k 4 f) (N : NormalForms (Alg k) 4 f)
    (over : ∀ i,N.outputs i=geometric (H.outputs i)) (line : singleLine N.base) :
    ∃ j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2), ∀ x,H.mapValue x=0 ↔ (j x).2=0 := by
  let ι := algebraMap k (Alg k)
  obtain ⟨V,rank,level⟩ := normalForms_singleLine_zeroFiber N line
  have stable (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) 4) (hx : x∈V) :
      extendVec σ.toRingHom x∈V := by
    have hz : N.mapValue x=0 := (Set.ext_iff.mp level x).mpr hx
    apply (Set.ext_iff.mp level _).mp
    funext i
    have fixed : map σ.toRingHom (N.outputs i)=N.outputs i := by
      rw [over,geometric,MvPolynomial.map_map]
      exact congrArg (fun h : k →+* Alg k ↦ map h (H.outputs i)) (RingHom.ext σ.commutes)
    have eq := MvPolynomial.map_eval σ.toRingHom x (N.outputs i)
    rw [fixed,show eval x (N.outputs i)=0 from congrFun hz i,map_zero] at eq
    exact eq.symm
  let W := planeFieldPoints k V
  have desc : baseSpace W=V := baseSpace_of_galoisStable V (fun σ ↦ by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact stable σ x hx
    · exact fun x hx ↦ ⟨_,stable σ.symm x hx,funext fun i ↦ σ.apply_symm_apply (x i)⟩)
  have rk : finrank k W=2 := by rw [←baseSpace_finrank W,desc,rank]
  obtain ⟨j,J,extn,ker⟩ := endpointRationalBlock_frames W rk (s:=2) rfl
  have lift {m : ℕ} (x : Vec k m) : extendVec ι x=0 ↔ x=0 := by
    simp [funext_iff,extendVec]
  refine ⟨j,fun x ↦ ?_⟩
  have values : N.mapValue (extendVec ι x)=extendVec ι (H.mapValue x) := by
    funext i
    rw [NormalForms.mapValue,over i]
    exact (MvPolynomial.map_eval ι x (H.outputs i)).symm
  calc
    H.mapValue x=0 ↔ N.mapValue (extendVec ι x)=0 := by rw [values,lift]
    _ ↔ extendVec ι x∈V := Set.ext_iff.mp level _
    _ ↔ (J (extendVec ι x)).2=0 := desc ▸ (ker _).symm
    _ ↔ (j x).2=0 := by rw [extn,lift]

/-- On the surviving orthogonality equation, vanishing of the translated
quadratic output is exactly vanishing of the cleared scalar frequency. -/
theorem normalPair_centre_zero_iff {k : Type} [Field k] {t f : ℕ} (H : NormalForms k t f)
    (x p : Vec k t) (v : Vec k f) (b r : k) (nonopp : b*r*(b+r)≠0)
    (left : H.mapValue x≠0) (right : H.mapValue (x+p)≠0)
    (matchFreq : b • H.mapValue x+r • H.mapValue (x+p)= -v) :
    H.mapValue (x+(r/(b+r)) • p)=0 ↔ (b+r) • v+(b*r) • H.mapValue p=0 := by
  let z := Fin.append x (![b,r] : Vec k 2)
  have head : front z=x := funext (Fin.append_left _ _)
  have tail : back z=(![b,r] : Vec k 2) := funext (Fin.append_right _ _)
  have inF : z∈twoEndpointFiber H p v := by
    simpa only [twoEndpointFiber,Set.mem_ofPred_eq,head,tail,Matrix.cons_val_zero,Matrix.cons_val_one]
      using And.intro nonopp ⟨left,right,matchFreq⟩
  have eq := twoEndpoint_clearedCentre H p v inF
  simp only [head,tail,Matrix.cons_val_zero,Matrix.cons_val_one] at eq
  have nz : b+r≠0 := right_ne_zero_of_mul nonopp
  have shift : (b+r) • x+r • p=(b+r) • (x+(r/(b+r)) • p) := by
    rw [smul_add,smul_smul,show (b+r)*(r/(b+r))=r by field_simp]
  have scale (w : Vec k t) : H.mapValue ((b+r) • w)=(b+r)^2 • H.mapValue w :=
    funext fun i ↦ (H.quadratic i).eval_smul _ _
  rw [shift,scale] at eq
  calc
    _ ↔ (b+r)^2 • H.mapValue (x+(r/(b+r)) • p)=0 := by simp [nz]
    _ ↔ _ := by rw [eq,neg_eq_zero]

/-- Partition of the original masked nonopposite sum into the parameter
test for nonzero centre and the physical zero-centre plane sum. -/
theorem normalPair_splitPhysicalCentre {k : Type} [Field k] [Fintype k] {n t f : ℕ}
    (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) :
    let S := {x | H.mapValue (e x).2≠0}
    scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      scalarPiece ψ F S (fun u _ b r ↦ b*r*(b+r)≠0 ∧
        (b+r) • normalCovector e l+(b*r) • H.mapValue (e u).2≠0) h l+
      scalarPiece ψ F S (fun u x b r ↦ b*r*(b+r)≠0 ∧ H.mapValue (e (x+(r/(b+r)) • u)).2=0) h l := by
  intro S
  let U := {x | H.mapValue x≠0}
  let p := (e h).2
  let v := normalCovector e l
  let a (b r : k) := (b+r) • v+(b*r) • H.mapValue p
  let k₁ := fun (_x : Vec k t) (b r : k) ↦ b*r*(b+r)≠0 ∧ a b r≠0
  let k₂ := fun (x : Vec k t) (b r : k) ↦ b*r*(b+r)≠0 ∧ H.mapValue (x+(r/(b+r)) • p)=0
  have move (x u : Vec k n) (c : k) : (e (x+c • u)).2=(e x).2+c • (e u).2 := by
    rw [map_add,map_smul]; rfl
  simp only [move]
  change scalarPiece ψ F {y | (e y).2∈U} _ h l=
    scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ k₁ (e y).2 b r) h l+
    scalarPiece ψ F {y | (e y).2∈U} (fun _ y b r ↦ k₂ (e y).2 b r) h l
  rw [normalPair_sumCoordinatesOn F e U _ _ form ψ nt,
    normalPair_sumCoordinatesOnWhere F e U _ _ form ψ nt h l k₁,
    normalPair_sumCoordinatesOnWhere F e U _ _ form ψ nt h l k₂,←mul_add]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*z)
  simp only [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases active : ((x∈U ∧ x+p∈U) ∧ b*r*(b+r)≠0) ∧ b • H.mapValue x+r • H.mapValue (x+p)= -v
  · have eq := normalPair_centre_zero_iff H x p v b r active.1.2 active.1.1.1 active.1.1.2 active.2
    by_cases z : a b r=0
    · rw [ite_eq_left active,ite_eq_right (fun q ↦ q.1.2.2 z),
        ite_eq_left ⟨⟨active.1.1,active.1.2,eq.mpr z⟩,active.2⟩,zero_add]
    · rw [ite_eq_left active,ite_eq_left ⟨⟨active.1.1,active.1.2,z⟩,active.2⟩,
        ite_eq_right (fun q ↦ z (eq.mp q.1.2.2)),add_zero]
  · simp only [k₁,k₂]
    rw [ite_eq_right active,ite_eq_right (fun q ↦ active ⟨⟨q.1.1,q.1.2.1⟩,q.2⟩),
      ite_eq_right (fun q ↦ active ⟨⟨q.1.1,q.1.2.1⟩,q.2⟩),add_zero]

/-- The two centre estimates transfer to the full original sum on the
same deleted locus. The diagonal in the displacement variable is omitted. -/
private theorem joinCentreRows {k : Type} [Field k] [Fintype k] {n t f : ℕ}
    (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (ψ : AddChar k ℂ) (nt : ψ≠1) {Z : Set (Vec (Alg k) n)}
    (mask : {x : Vec k n | ¬geomGrid Z x}={x | H.mapValue (e x).2≠0})
    {A B : List (ℝ × ℕ)} {c d : ℕ} {C D : ℝ} (nc : 0≤C) (nd : 0≤D)
    (nonzero : rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | H.mapValue (e x).2≠0}
      (fun u _ b r ↦ b*r*(b+r)≠0 ∧ (b+r) • normalCovector e (back z)+(b*r) • H.mapValue (e u).2≠0)
      (front z) (back z)) A c C)
    (zero : rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | H.mapValue (e x).2≠0}
      (fun _ x b r ↦ b*r*(b+r)≠0 ∧ H.mapValue (e (x+(r/(b+r)) • front z)).2=0)
      (front z) (back z)) B d D) :
    rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else scalarPiece ψ F {x | ¬geomGrid Z x}
      (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) (A++B) (c+d) (C+D) := by
  obtain ⟨T,sets,bounds⟩ := rows_add nc nd nonzero zero
  refine ⟨T,sets,fun z ↦ ?_⟩
  obtain ⟨a,ha,inside,cap⟩ := bounds z
  refine ⟨a,ha,inside,?_⟩
  by_cases diagonal : front z=0
  · simpa only [diagonal,ite_true,norm_zero] using (norm_nonneg _).trans cap
  · simp only [diagonal,ite_false,mask]
    rw [normalPair_splitPhysicalCentre F e H form ψ nt]
    exact cap

/-- The two nonzero-centre rows and the four zero-centre rows satisfy the
fifth-scale budget in the eleven effective coordinates. -/
theorem sevenOutput_effectiveNonoppositeRows : SingleLineEffectiveNonoppositeRows 7 := by
  obtain ⟨C,b,pos,estimate⟩ := sevenOutput_nonzeroCentre_rows
  obtain ⟨d,van⟩ := RationalPlaneZeroCentre.split_zeroCentreRows 7 (by decide)
  refine ⟨3,23,b+d,[(6,0),(7,3)]++finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 7),C+2,by positivity,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with first | last
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl | rfl <;> norm_num
    obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp last
    fin_cases i <;> norm_num [RationalPlaneZeroCentre.splitCentreRow]
  intro k _ _ F char geo model
  have large : 3<ringChar k := (le_max_left ..).trans_lt char
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  have odd : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))
  have size : 3<Fintype.card k := large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨e,H,N,line,_,_,over,form⟩ := sevenOutput_singleLine_rationalFrame geo.1 odd model
  obtain ⟨j,ground⟩ := singleLine_groundBaseFrame H N over line
  obtain ⟨V,rk,base⟩ := normalForms_singleLine_zeroFiber N line
  have cod : codimAtLeast {x | N.mapValue x=0} 2 := by
    refine Or.inr ⟨by decide,?_⟩
    change affineDim (N.fiber 0)≤_
    rw [base,subspace_affineDim,rk]
  obtain ⟨Z,cx,dz,mask⟩ := normalOutput_deletedLocus e H N over cod
  refine ⟨Z,cx,dz,fun ψ nt ↦ ?_⟩
  exact joinCentreRows F e H form ψ nt mask pos.le (by norm_num)
    (estimate k F e H N line over form ψ nt)
    (van k F geo.1 e j H form ground ψ nt (by omega) size)

/-- The seven-output branch of `Claim.singleLineSmallFibers`, at every height over each fixed number
field and uniformly in the cubic and its original vertex dimension. -/
theorem sevenOutput_singleLine_sharp_proved (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 7 F) :=
  singleLine_sharp_of_nonopposite 7 (by decide) sevenOutput_effectiveNonoppositeRows K n

end DimensionGrowth
