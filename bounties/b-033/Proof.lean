import OrcaWhirlpoolMath
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
open Aeneas Aeneas.Std Result orca_whirlpool_math core.result.Result.Insts.CoreOpsTry core.result.Result.Insts.CoreOpsTry_traitFromResidualResult
namespace B030
abbrev U256:=math.u256_math.U256Muldiv
def q148 (w:U256):ℕ:=(w.items.val.map UScalar.val).getD 0 0 +
  (w.items.val.map UScalar.val).getD 1 0*2^64 +
  (w.items.val.map UScalar.val).getD 2 0*2^128 +
  (w.items.val.map UScalar.val).getD 3 0*2^192
def word (w:U256) (i:ℕ):ℕ:=(w.items.val.map UScalar.val).getD i 0
lemma q125 (w:U256):q148 w=word w 0+word w 1*2^64+word w 2*2^128+word w 3*2^192:=rfl
lemma q149 (w:U256):∃a b c d:U64,w.items.val=[a,b,c,d]:=by
  have hlen:w.items.val.length=4:=w.items.property;exact List.length_eq_four.mp hlen
lemma q135 (w:U256) (i:ℕ) (hi:i < 4):word w i < 2^64:=by
  obtain ⟨a,b,c,d,hw⟩:=q149 w
  interval_cases i <;> simp [word,hw] <;> scalar_tac
lemma q117 (w:U256):q148 w < 2^256:=by
  rw [q125];have h0:=q135 w 0 (by norm_num)
  have h1:=q135 w 1 (by norm_num)
  have h2:=q135 w 2 (by norm_num)
  have h3:=q135 w 3 (by norm_num)
  omega
lemma q41 (w:U256) (i:ℕ) (hi:i < 4):word w i=q148 w/2^(64*i)%2^64:=by
  rw [q125];have h0:=q135 w 0 (by norm_num)
  have h1:=q135 w 1 (by norm_num)
  have h2:=q135 w 2 (by norm_num)
  have h3:=q135 w 3 (by norm_num)
  interval_cases i <;> omega
lemma q61 {α:Type} {m:Result α} {p:α → Prop} (h:m⦃z=>p z⦄):∃z,m=ok z∧p z:=by
  cases m with
  | ret z=>exact ⟨z,rfl,by simpa using h⟩
  | vis e k=>simp at h
  | div=>simp at h
lemma q93 (x n:ℕ):x &&& (2^n-1)=x%2^n:=by
  apply Nat.eq_of_testBit_eq
  intro i;simp
theorem q73 (x:U128):U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x⦃z=>z.val=x.val%2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128;simp only [math.u256_math.U64_MAX,bind_ok];simp [U64.rMax];rw [show (18446744073709551615:ℕ)=2^64-1 by norm_num,q93]
  norm_num
theorem q144 (x:U128):U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x⦃z=>z.val=x.val%2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo;simp only [math.u256_math.U64_MAX,bind_ok,lift];simp [U64.rMax];rw [show (18446744073709551615:ℕ)=2^64-1 by norm_num,q93]
  norm_num
theorem q141 (x:U128):U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x⦃z=>z.val=x.val/2^64⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi;simp only [math.u256_math.U64_RESOLUTION]
  step
  have hx:x.val < 2^128:=by scalar_tac
  simp [Nat.shiftRight_eq_div_pow] at i_post ⊢
  omega
theorem q112 (hi lo:U64):math.u256_math.hi_lo hi lo⦃z=>z.val=hi.val*2^64+lo.val⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;unfold math.u256_math.hi_lo;simp only [math.u256_math.U64_RESOLUTION]
  step*
  have hhi:hi.val < 2^64:=by scalar_tac
  have hlo:lo.val < 2^64:=by scalar_tac
  simp [i_post,i2_post,i1_post,Nat.shiftLeft_eq,U128.size,U128.numBits]
  have hlt:hi.val*18446744073709551616 < 2^128:=by
    have h:=(Nat.mul_lt_mul_right (show 0 < 18446744073709551616 by norm_num)).mpr hhi
    norm_num at h ⊢
    omega
  norm_num at hlt
  rw [Nat.mod_eq_of_lt hlt];have h2:(18446744073709551616:ℕ)=2^64:=by norm_num
  rw [h2,mul_comm hi.val (2^64)];exact (Nat.two_pow_add_eq_or_of_lt hlo hi.val).symm
theorem q49 (h l:U128):math.u256_math.U256Muldiv.new h l⦃w=>(w.items.val.map UScalar.val)=[l.val%2^64,l.val/2^64,h.val%2^64,h.val/2^64]⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;unfold math.u256_math.U256Muldiv.new
  step*
  simp [i_post,i1_post,i2_post,i3_post]
theorem q128 (h l:U128):math.u256_math.U256Muldiv.new h l⦃w=>q148 w=h.val*2^128+l.val⦄:=by
  apply Aeneas.Std.WP.spec_mono (q49 h l)
  intro w hw;have hl:l.val < 2^128:=by scalar_tac
  have hh:h.val < 2^128:=by scalar_tac
  simp [q148,hw]
  omega
theorem q122 (w:U256):math.u256_math.U256Muldiv.copy w⦃w'=>w'=w⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;unfold math.u256_math.U256Muldiv.copy
  step*
  rw [s2_post,s1_post,to_slice_mut_back_post]
  cases w
  simp [Array.from_slice,Array.to_slice]
theorem q67 (w:U256) (i:Usize) (hi:i.val < 4):math.u256_math.U256Muldiv.get_word w i⦃z=>z.val=word w i.val⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;unfold math.u256_math.U256Muldiv.get_word
  step*
  obtain ⟨a,b,c,d,hw⟩:=q149 w
  set k:=i.val with hk
  interval_cases k <;> simp [word,hw,z_post,← hk]
theorem q22 (w:U256) (idx:Usize) (hi:idx.val < 4):math.u256_math.U256Muldiv.get_word_u128 w idx⦃z=>z.val=word w idx.val⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hi':=hi;unfold math.u256_math.U256Muldiv.get_word_u128
  step*
  obtain ⟨a,b,c,d,hw⟩:=q149 w
  set k:=idx.val with hk
  have hk4:k < 4:=hi'
  interval_cases k <;> simp [word,hw,i_post,← hk]
lemma q127 {w w':U256} {i:Usize} {x:U64} (hw':w'.items.val=w.items.val.set i.val x) (hi:i.val < 4) (idx:ℕ) (hidx:idx < 4):word w' idx=if idx=i.val then x.val else word w idx:=by
  obtain ⟨a,b,c,d,hw⟩:=q149 w
  interval_cases h1:idx <;> interval_cases h2:i.val <;> simp [word,hw,hw']
theorem q32 (w:U256) (i:Usize) (x:U64) (hi:i.val < 4):math.u256_math.U256Muldiv.update_word w i x⦃w'=>q148 w'+word w i.val*2^(64*i.val)=q148 w+x.val*2^(64*i.val)∧(∀j:ℕ,j < 4 → j ≠ i.val → word w' j=word w j)∧word w' i.val=x.val⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;unfold math.u256_math.U256Muldiv.update_word
  step*
  have hw':({ items:=a }:U256).items.val=w.items.val.set i.val x:=by
    simp [a_post]
  have hword:∀idx:ℕ,idx < 4 → word { items:=a } idx=if idx=i.val then x.val else word w idx:=fun idx hidx=>q127 hw' hi idx hidx
  refine ⟨?_,fun j hj hjne=>by rw [hword j hj,if_neg hjne],
    by rw [hword i.val hi,if_pos rfl]⟩
  have h0:=hword 0 (by norm_num)
  have h1:=hword 1 (by norm_num)
  have h2:=hword 2 (by norm_num)
  have h3:=hword 3 (by norm_num)
  rw [q125,q125,h0,h1,h2,h3]
  interval_cases h:i.val <;> simp <;> omega
theorem q17 (s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)):core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) s
     ⦃p=>if s.iter.start.val < s.iter.end.val then
          ∃e:Usize,p.1=some e∧e.val=s.iter.end.val-1∧p.2.iter=⟨s.iter.start,e⟩
        else p.1=none∧p.2.iter=s.iter⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32
  cases s with
  | mk r =>
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next;simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back]
    by_cases hlt:r.start.val < r.end.val
    · have hlt':core.iter.range.StepUsize.partialOrdInst.lt r.start r.end=ok true:=by
        show ok (decide (r.start.val < r.end.val))=ok true;simp [hlt]
      rw [hlt'];simp only [bind_ok,↓reduceIte];have hb:core.iter.range.Step.backward_checked core.iter.range.StepUsize r.end 1#usize=ok (some (UScalar.ofNatCore (r.end.val-1) (by have:=r.end.hBounds;omega))):=by
        show core.iter.range.UScalarStep.backward_checked r.end 1#usize=_;unfold core.iter.range.UScalarStep.backward_checked;rw [dif_pos (show (1#usize).val ≤ r.end.val by simp;omega)]
        simp
      have hb_spec:core.iter.range.Step.backward_checked core.iter.range.StepUsize r.end 1#usize
         ⦃b=>∃e:Usize,b=some e∧e.val=r.end.val-1⦄:=by
        rw [hb];simp
      step*
      simp [x_post,x_post1,hlt]
    · have hlt':core.iter.range.StepUsize.partialOrdInst.lt r.start r.end=ok false:=by
        show ok (decide (r.start.val < r.end.val))=ok false;simp [hlt]
      rw [hlt'];simp [hlt]
def q154 (a:Std.Array U64 4#usize) (i:ℕ):ℕ:=(a.val.map UScalar.val).getD i 0
theorem q12 (arr:Std.Array U64 4#usize) (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val ≤ 4) (hzero:∀i:ℕ,iter.iter.end.val ≤ i → i < 4 → q154 arr i=0):math.u256_math.U256Muldiv.num_words_loop iter arr⦃t=>t.val ≤ 4∧(∀i:ℕ,t.val ≤ i → i < 4 → q154 arr i=0)∧(t.val=0∨q154 arr (t.val-1) ≠ 0)⦄:=by
  unfold math.u256_math.U256Muldiv.num_words_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)=>s.iter.end.val)
    (inv:=fun s=>s.iter.start.val=0∧s.iter.end.val ≤ 4∧∀i:ℕ,s.iter.end.val ≤ i → i < 4 → q154 arr i=0)
    (post:=fun t:Usize=>t.val ≤ 4∧(∀i:ℕ,t.val ≤ i → i < 4 → q154 arr i=0)∧(t.val=0∨q154 arr (t.val-1) ≠ 0))
    (body:=fun s=>math.u256_math.U256Muldiv.num_words_loop.body arr s)
    (x:=iter)
  · intro s hinv
    obtain ⟨hs,he4,hz⟩:=hinv;unfold math.u256_math.U256Muldiv.num_words_loop.body
    apply Aeneas.Std.WP.spec_bind (q17 s)
    intro ⟨o,iter1⟩ o_post
    by_cases hk:0 < s.iter.end.val
    · rw [if_pos (show s.iter.start.val < s.iter.end.val by omega)] at o_post
      obtain ⟨e,hoe,heval,hiter⟩:=o_post;subst hoe;have hev:e.val ≤ 3:=by omega
      obtain ⟨a,b,c,d,harr⟩:∃a b c d:U64,arr.val=[a,b,c,d]:=List.length_eq_four.mp arr.property
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec arr e (by simp [Array.length,harr];omega))
      intro i1 i1_post;have hi1:i1.val=q154 arr e.val:=by
        set k:=e.val with hk_e
        have hk4:k ≤ 3:=hev
        interval_cases k <;> simp [q154,harr,i1_post,← hk_e]
      by_cases hi1z:i1=0#u64
      · have hne:¬((i1 != 0#u64)=true):=by simp [hi1z]
        rw [if_neg hne];simp only [WP.spec_ok];have hend1:iter1.iter.end.val=e.val:=by rw [hiter]
        refine ⟨⟨by rw [hiter];exact hs,by omega,?_⟩,by
          have:iter1.iter.end.val=e.val:=by rw [hiter]
          omega⟩
        intro i hi hi4
        by_cases hie:i=e.val
        · subst hie
          rw [← hi1,hi1z];rfl
        · apply hz i _ hi4
          have:iter1.iter.end.val=e.val:=by rw [hiter]
          omega
      · have hne:(i1 != 0#u64)=true:=by simp [hi1z]
        rw [if_pos hne];have hmax:e.val+(1#usize).val ≤ Usize.max:=by
          cases System.Platform.numBits_eq with
          | inl hnb=>simp [Usize.max,Usize.numBits,hnb];omega
          | inr hnb=>simp [Usize.max,Usize.numBits,hnb];omega
        apply Aeneas.Std.WP.spec_bind (Usize.add_spec hmax)
        intro i2 hi2_post;simp only [WP.spec_ok];simp at hi2_post
        refine ⟨by omega,?_,Or.inr ?_⟩
        · intro i hi hi4
          apply hz i _ hi4
          omega
        · have:i2.val-1=e.val:=by omega
          rw [this,← hi1];intro hcon
          apply hi1z
          apply UScalar.eq_of_val_eq
          simp [hcon]
    · rw [if_neg (show ¬s.iter.start.val < s.iter.end.val by omega)] at o_post
      obtain ⟨ho,hiter⟩:=o_post;subst ho;change (ok (ControlFlow.done (0#usize)))⦃_⦄;simp only [WP.spec_ok]
      refine ⟨by decide,?_,Or.inl rfl⟩
      intro i _ hi4;exact hz i (by omega) hi4
  · exact ⟨hstart,hend,hzero⟩
theorem q57 (w:U256):math.u256_math.U256Muldiv.num_words w⦃t=>t.val ≤ 4∧q148 w < 2^(64*t.val)∧(t.val=0 → q148 w=0)∧(0 < t.val → 2^(64*(t.val-1)) ≤ q148 w)⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;unfold math.u256_math.U256Muldiv.num_words
  step*
  have hstart:iter.iter.start.val=0:=by simp [iter_post]
  have hend:iter.iter.end.val=4:=by simp [iter_post,s_post]
  apply Aeneas.Std.WP.spec_mono
    (q12 w.items iter hstart (by omega) (fun i hi hi4=>by omega))
  intro t ht;obtain ⟨ht4,hz,htop⟩:=ht;have hw0:word w 0 < 2^64:=q135 w 0 (by norm_num)
  have hw1:word w 1 < 2^64:=q135 w 1 (by norm_num)
  have hw2:word w 2 < 2^64:=q135 w 2 (by norm_num)
  have hw3:word w 3 < 2^64:=q135 w 3 (by norm_num)
  have hz':∀i:ℕ,t.val ≤ i → i < 4 → word w i=0:=hz;have htop':t.val=0∨word w (t.val-1) ≠ 0:=htop;have hz0:t.val ≤ 0 → word w 0=0:=fun h=>hz' 0 h (by norm_num)
  have hz1:t.val ≤ 1 → word w 1=0:=fun h=>hz' 1 h (by norm_num)
  have hz2:t.val ≤ 2 → word w 2=0:=fun h=>hz' 2 h (by norm_num)
  have hz3:t.val ≤ 3 → word w 3=0:=fun h=>hz' 3 h (by norm_num)
  have htop1:t.val=1 → word w 0 ≠ 0:=by
    intro h;rw [h] at htop';simpa using htop'
  have htop2:t.val=2 → word w 1 ≠ 0:=by
    intro h;rw [h] at htop';simpa using htop'
  have htop3:t.val=3 → word w 2 ≠ 0:=by
    intro h;rw [h] at htop';simpa using htop'
  have htop4:t.val=4 → word w 3 ≠ 0:=by
    intro h;rw [h] at htop';simpa using htop'
  refine ⟨ht4,?_,?_,?_⟩
  · interval_cases h:t.val <;> rw [q125] <;> omega
  · intro ht0
    have h0:=hz' 0 (by omega) (by norm_num)
    have h1:=hz' 1 (by omega) (by norm_num)
    have h2:=hz' 2 (by omega) (by norm_num)
    have h3:=hz' 3 (by omega) (by norm_num)
    simp [q125,h0,h1,h2,h3]
  · intro ht0
    interval_cases h:t.val <;> rw [q125] <;> omega
theorem q25 (w:U256) (hw:q148 w < 2^128):math.u256_math.U256Muldiv.try_into_u128 w
     ⦃r=>∃u:U128,r=core.result.Result.Ok u∧u.val=q148 w⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.try_into_u128
  apply Aeneas.Std.WP.spec_bind (q57 w)
  intro i i_post;obtain ⟨hi4,hi_lt,hi0,hi_ge⟩:=i_post;have hi2:i.val ≤ 2:=by
    by_contra hcon
    push Not at hcon
    have hge:=hi_ge (by omega)
    interval_cases h:i.val <;> norm_num at hge hw <;> omega
  have hnot:¬(i > 2#usize):=by scalar_tac
  rw [if_neg hnot]
  step*
  · simp [math.u256_math.U64_RESOLUTION]
  refine ⟨i6,rfl,?_⟩
  have hw0:word w 0 < 2^64:=q135 w 0 (by norm_num)
  have hw1:word w 1 < 2^64:=q135 w 1 (by norm_num)
  have hw2:word w 2 < 2^64:=q135 w 2 (by norm_num)
  have hw3:word w 3 < 2^64:=q135 w 3 (by norm_num)
  have hi1:i1.val=word w 1:=by
    obtain ⟨a,b,c,d,hw'⟩:=q149 w;simp [word,hw',i1_post]
  have hi4':i4.val=word w 0:=by
    obtain ⟨a,b,c,d,hw'⟩:=q149 w;simp [word,hw',i4_post]
  have hi3:i3.val=word w 1*2^64:=by
    simp [i3_post,i2_post,hi1,math.u256_math.U64_RESOLUTION,Nat.shiftLeft_eq,U128.size,U128.numBits]
    have hlt:word w 1*18446744073709551616 < 2^128:=by omega
    norm_num at hlt ⊢
    omega
  have hi5:i5.val=word w 0:=by simp [i5_post,hi4']
  have hi6:i6.val=i3.val ||| i5.val:=by simp [i6_post]
  rw [hi6,hi3,hi5,mul_comm (word w 1) (2^64)];rw [q125] at hw ⊢;have h23:word w 2=0∧word w 3=0:=by omega
  rw [h23.1,h23.2];simp only [zero_mul,add_zero];rw [add_comm,mul_comm (word w 1) (2^64)];exact (Nat.two_pow_add_eq_or_of_lt hw0 (word w 1)).symm
theorem q19 (x:U64) (hx:x.val ≠ 0):(lift (core.num.U64.leading_zeros x):Result U32)⦃s=>s.val < 64∧2^(63-s.val) ≤ x.val∧x.val < 2^(64-s.val)⦄:=by
  have hx64:x.val < 2^64:=by scalar_tac
  have hlog_le:Nat.log 2 x.val ≤ 63:=by
    by_contra h
    push_neg at h
    have h1:2^64 ≤ 2^(Nat.log 2 x.val):=Nat.pow_le_pow_right (by norm_num) h
    have h2:2^(Nat.log 2 x.val) ≤ x.val:=Nat.pow_log_le_self 2 hx;omega
  have hpow_le:2^(Nat.log 2 x.val) ≤ x.val:=Nat.pow_log_le_self 2 hx;have hlt_pow:x.val < 2^(Nat.log 2 x.val+1):=Nat.lt_pow_succ_log_self (by norm_num) x.val
  simp only [lift,WP.spec_ok];show (core.num.U64.leading_zeros x).val < 64∧_;have hbv:x.bv ≠ 0:=by
    intro hcon
    apply hx
    have h:=congrArg BitVec.toNat hcon;simpa using h
  have hval:(core.num.U64.leading_zeros x).val=64-Nat.log 2 x.val-1:=by
    simp only [core.num.U64.leading_zeros,Aeneas.Std.BitVec.leadingZeros,hbv,if_false];show (BitVec.ofNat 32 (64-Nat.log 2 x.val-1)).toNat=_;rw [BitVec.toNat_ofNat];exact Nat.mod_eq_of_lt (by norm_num;omega)
  rw [hval]
  refine ⟨by omega,?_,?_⟩
  · have:63-(64-Nat.log 2 x.val-1)=Nat.log 2 x.val:=by omega
    rw [this];exact hpow_le
  · have:64-(64-Nat.log 2 x.val-1)=Nat.log 2 x.val+1:=by omega
    rw [this];exact hlt_pow
lemma q35 {a b s:ℕ} (ha:a%2^s=0) (hb:b < 2^s):a ||| b=a+b:=by
  have ha2:a=2^s*(a/2^s):=by
    have h:=Nat.div_add_mod a (2^s);omega
  conv_lhs=>rw [ha2]
  conv_rhs=>rw [ha2]
  exact (Nat.two_pow_add_eq_or_of_lt hb (a/2^s)).symm
lemma q84 {x y s:ℕ} (hx:x < 2^64) (hy:y < 2^64) (hs:0 < s) (hs64:s < 64):(x*2^s)%2^64 ||| y/2^(64-s)=(x*2^s)%2^64+y/2^(64-s):=by
  apply q35 (s:=s)
  · have h1:(x*2^s)%2^s=0:=by
      rw [mul_comm];exact Nat.mul_mod_right _ _
    have h2:((x*2^s)%2^64)%2^s=(x*2^s)%2^s:=by
      apply Nat.mod_mod_of_dvd
      exact ⟨2^(64-s),by rw [← pow_add];congr 1;omega⟩
    rw [h2,h1]
  · have hy':y < 2^64:=hy
    have hT:0 < 2^(64-s):=by positivity
    rw [Nat.div_lt_iff_lt_mul hT]
    calc y < 2^64:=hy'
      _=2^s*2^(64-s):=by rw [← pow_add];congr 1;omega
lemma q72 {x y s:ℕ} (hx:x < 2^64) (hy:y < 2^64) (hs:0 < s) (hs64:s < 64):x/2^s ||| (y*2^(64-s))%2^64=x/2^s+(y%2^s)*2^(64-s):=by
  have hmod:(y*2^(64-s))%2^64=(y%2^s)*2^(64-s):=by
    have hdecomp:y=2^s*(y/2^s)+y%2^s:=(Nat.div_add_mod y (2^s)).symm;have hlt:(y%2^s)*2^(64-s) < 2^64:=by
      have h1:y%2^s < 2^s:=Nat.mod_lt _ (by positivity)
      have h2:(y%2^s)*2^(64-s) < 2^s*2^(64-s):=Nat.mul_lt_mul_right (by positivity) |>.mpr h1
      have h3:2^s*2^(64-s)=2^64:=by rw [← pow_add];congr 1;omega
      omega
    have hfirst:2^s*(y/2^s)*2^(64-s)=2^64*(y/2^s):=by
      rw [mul_comm (2^s) (y/2^s),mul_assoc,show 2^s*2^(64-s)=2^64 by rw [← pow_add];congr 1;omega,mul_comm]
    conv_lhs=>rw [hdecomp,add_mul,hfirst,add_comm]
    rw [Nat.add_mul_mod_self_left];exact Nat.mod_eq_of_lt hlt
  rw [hmod,Nat.or_comm,add_comm]
  apply q35 (s:=64-s)
  · rw [mul_comm];exact Nat.mul_mod_right _ _
  · have hT:0 < 2^s:=by positivity
    rw [Nat.div_lt_iff_lt_mul hT]
    calc x < 2^64:=hx
      _=2^(64-s)*2^s:=by rw [← pow_add];congr 1;omega
theorem q6 (s:U32) (w:U256) (hs:s.val < 64):math.u256_math.U256Muldiv.shift_left_loop0 s w⦃p=>p.1=s∧p.2=w⦄:=by
  unfold math.u256_math.U256Muldiv.shift_left_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun p:U32 × U256=>p.1.val)
    (inv:=fun p=>p.1=s∧p.2=w)
    (post:=fun p:U32 × U256=>p.1=s∧p.2=w)
    (body:=fun p=>math.u256_math.U256Muldiv.shift_left_loop0.body p.1 p.2)
    (x:=(s,w))
  · intro p hinv
    obtain ⟨rfl,rfl⟩:=hinv;unfold math.u256_math.U256Muldiv.shift_left_loop0.body;simp only [math.u256_math.U64_RESOLUTION];have hlt:¬(p.1 >= 64#u32):=by scalar_tac
    rw [if_neg hlt];simp
  · exact ⟨rfl,rfl⟩
theorem q4 (s:U32) (w:U256) (hs:s.val < 64):math.u256_math.U256Muldiv.shift_right_loop0 s w⦃p=>p.1=s∧p.2=w⦄:=by
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun p:U32 × U256=>p.1.val)
    (inv:=fun p=>p.1=s∧p.2=w)
    (post:=fun p:U32 × U256=>p.1=s∧p.2=w)
    (body:=fun p=>math.u256_math.U256Muldiv.shift_right_loop0.body p.1 p.2)
    (x:=(s,w))
  · intro p hinv
    obtain ⟨rfl,rfl⟩:=hinv;unfold math.u256_math.U256Muldiv.shift_right_loop0.body;simp only [math.u256_math.U64_RESOLUTION];have hlt:¬(p.1 >= 64#u32):=by scalar_tac
    rw [if_neg hlt];simp
  · exact ⟨rfl,rfl⟩
def q136 (s x y:ℕ):ℕ:=(x*2^s)%2^64+y/2^(64-s)
def q143 (s x y:ℕ):ℕ:=x/2^s+(y%2^s)*2^(64-s)
theorem q8 (s:U32) (w:U256) (hs:0 < s.val) (hs64:s.val < 64) (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hstart:iter.iter.start.val=1) (hend:iter.iter.end.val=4):math.u256_math.U256Muldiv.shift_left_loop1 iter s w⦃w'=>word w' 0=word w 0∧∀i:ℕ,1 ≤ i → i < 4 → word w' i=q136 s.val (word w i) (word w (i-1))⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.shift_left_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun p:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256=>p.1.iter.end.val)
    (inv:=fun p=>p.1.iter.start.val=1∧1 ≤ p.1.iter.end.val∧p.1.iter.end.val ≤ 4∧(∀i:ℕ,i < p.1.iter.end.val → i < 4 → word p.2 i=word w i)∧(∀i:ℕ,p.1.iter.end.val ≤ i → i < 4 → word p.2 i=q136 s.val (word w i) (word w (i-1))))
    (post:=fun w':U256=>word w' 0=word w 0∧∀i:ℕ,1 ≤ i → i < 4 → word w' i=q136 s.val (word w i) (word w (i-1)))
    (body:=fun p=>math.u256_math.U256Muldiv.shift_left_loop1.body s p.1 p.2)
    (x:=(iter,w))
  · intro p hinv
    obtain ⟨hstart,hk1,hk4,hlow,hhigh⟩:=hinv;unfold math.u256_math.U256Muldiv.shift_left_loop1.body
    apply Aeneas.Std.WP.spec_bind (q17 p.1)
    intro ⟨o,iter1⟩ o_post
    by_cases hk:1 < p.1.iter.end.val
    · rw [if_pos (show p.1.iter.start.val < p.1.iter.end.val by omega)] at o_post
      obtain ⟨e,hoe,heval,hiter⟩:=o_post;subst hoe;have he1:1 ≤ e.val:=by omega
      have he3:e.val ≤ 3:=by omega
      have hend1:iter1.iter.end.val=e.val:=by rw [hiter]
      have hstart1:iter1.iter.start.val=1:=by rw [hiter];exact hstart
      step*
      · simp [math.u256_math.U64_RESOLUTION];omega
      step*
      · simp [math.u256_math.U64_RESOLUTION] at i5_post ⊢;omega
      step*
      have hi1:i1.val=word w e.val:=by
        have h1:i1.val=word p.2 e.val:=by
          obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 p.2
          set k:=e.val with hk_e
          have hk4':k ≤ 3:=he3
          interval_cases k <;> simp [word,hw',i1_post,← hk_e]
        rw [h1,hlow e.val (by omega) (by omega)]
      have hi3:i3.val=e.val-1:=i3_post;have hi4:i4.val=word w (e.val-1):=by
        have h1:i4.val=word p.2 i3.val:=by
          obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 p.2
          set k:=i3.val with hk_i3
          have hk4':k ≤ 3:=by omega
          interval_cases k <;> simp [word,hw',i4_post,← hk_i3]
        rw [h1,hi3,hlow (e.val-1) (by omega) (by omega)]
      have hi7:i7.val=q136 s.val (word w e.val) (word w (e.val-1)):=by
        have hx:word w e.val < 2^64:=q135 w e.val (by omega)
        have hy:word w (e.val-1) < 2^64:=q135 w (e.val-1) (by omega)
        have h2:i2.val=(word w e.val*2^s.val)%2^64:=by
          simp [i2_post,hi1,Nat.shiftLeft_eq,U64.size,U64.numBits]
        have h6:i6.val=word w (e.val-1)/2^(64-s.val):=by
          have hi5:i5.val=64-s.val:=by
            simp [math.u256_math.U64_RESOLUTION] at i5_post
            omega
          simp [i6_post,hi4,hi5,Nat.shiftRight_eq_div_pow]
        have h7:i7.val=i2.val ||| i6.val:=by simp [i7_post]
        rw [h7,h2,h6,q84 hx hy hs hs64];rfl
      have hupd:({ items:=a }:U256).items.val=p.2.items.val.set e.val i7:=by simp [a_post]
      have hword:∀idx:ℕ,idx < 4 → word { items:=a } idx=if idx=e.val then i7.val else word p.2 idx:=fun idx hidx=>q127 hupd (by omega) idx hidx
      refine ⟨hstart1,by omega,by omega,?_,?_,by omega⟩
      · intro i hi hi4
        rw [hword i hi4,if_neg (by omega)]
        exact hlow i (by omega) hi4
      · intro i hi hi4
        by_cases hie:i=e.val
        · subst hie
          rw [hword e.val hi4,if_pos rfl,hi7]
        · rw [hword i hi4,if_neg hie]
          exact hhigh i (by omega) hi4
    · rw [if_neg (show ¬p.1.iter.start.val < p.1.iter.end.val by omega)] at o_post
      obtain ⟨ho,hiter⟩:=o_post;subst ho;change (ok (ControlFlow.done p.2))⦃_⦄;simp only [WP.spec_ok]
      constructor
      · exact hlow 0 (by omega) (by norm_num)
      · intro i hi hi4
        exact hhigh i (by omega) hi4
  · show iter.iter.start.val=1∧1 ≤ iter.iter.end.val∧iter.iter.end.val ≤ 4∧(∀i:ℕ,i < iter.iter.end.val → i < 4 → word w i=word w i)∧(∀i:ℕ,iter.iter.end.val ≤ i → i < 4 → word w i=q136 s.val (word w i) (word w (i-1)))
    exact ⟨hstart,by omega,by omega,fun i _ _=>rfl,fun i hi hi4=>by omega⟩
theorem q5 (s:U32) (w:U256) (hs:0 < s.val) (hs64:s.val < 64) (iter:core.ops.range.Range Usize) (hstart:iter.start.val=0) (hend:iter.end.val=3):math.u256_math.U256Muldiv.shift_right_loop1 iter s w⦃w'=>word w' 3=word w 3∧∀i:ℕ,i < 3 → word w' i=q143 s.val (word w i) (word w (i+1))⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun p:core.ops.range.Range Usize × U256=>3-p.1.start.val)
    (inv:=fun p=>p.1.end.val=3∧p.1.start.val ≤ 3∧(∀i:ℕ,i < p.1.start.val → i < 3 → word p.2 i=q143 s.val (word w i) (word w (i+1)))∧(∀i:ℕ,p.1.start.val ≤ i → i < 4 → word p.2 i=word w i))
    (post:=fun w':U256=>word w' 3=word w 3∧∀i:ℕ,i < 3 → word w' i=q143 s.val (word w i) (word w (i+1)))
    (body:=fun p=>math.u256_math.U256Muldiv.shift_right_loop1.body s p.1 p.2)
    (x:=(iter,w))
  · intro p hinv
    obtain ⟨hend,hk3,hlow,hhigh⟩:=hinv;unfold math.u256_math.U256Muldiv.shift_right_loop1.body
    apply Aeneas.Std.WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec p.1)
    intro ⟨o,iter1⟩ o_post;obtain ⟨o_post,hend1⟩:=o_post
    by_cases hk:p.1.start.val < 3
    · rw [if_pos (show p.1.start.val < p.1.end.val by omega)] at o_post
      obtain ⟨ho,hstart1⟩:=o_post;subst ho
      set e:=p.1.start with he_def
      have he2:e.val ≤ 2:=by omega
      step*
      · simp [math.u256_math.U64_RESOLUTION];omega
      step*
      · simp [math.u256_math.U64_RESOLUTION] at i5_post ⊢;omega
      step*
      have hi1:i1.val=word w e.val:=by
        have h1:i1.val=word p.2 e.val:=by
          obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 p.2
          set k:=e.val with hk_e
          have hk4':k ≤ 3:=by omega
          interval_cases k <;> simp [word,hw',i1_post,← hk_e]
        rw [h1,hhigh e.val (by omega) (by omega)]
      have hi3:i3.val=e.val+1:=i3_post;have hi4:i4.val=word w (e.val+1):=by
        have h1:i4.val=word p.2 i3.val:=by
          obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 p.2
          set k:=i3.val with hk_i3
          have hk4':k ≤ 3:=by omega
          interval_cases k <;> simp [word,hw',i4_post,← hk_i3]
        rw [h1,hi3,hhigh (e.val+1) (by omega) (by omega)]
      have hi7:i7.val=q143 s.val (word w e.val) (word w (e.val+1)):=by
        have hx:word w e.val < 2^64:=q135 w e.val (by omega)
        have hy:word w (e.val+1) < 2^64:=q135 w (e.val+1) (by omega)
        have h2:i2.val=word w e.val/2^s.val:=by
          simp [i2_post,hi1,Nat.shiftRight_eq_div_pow]
        have h6:i6.val=(word w (e.val+1)*2^(64-s.val))%2^64:=by
          have hi5:i5.val=64-s.val:=by
            simp [math.u256_math.U64_RESOLUTION] at i5_post
            omega
          simp [i6_post,hi4,hi5,Nat.shiftLeft_eq,U64.size,U64.numBits]
        have h7:i7.val=i2.val ||| i6.val:=by simp [i7_post]
        rw [h7,h2,h6,q72 hx hy hs hs64];rfl
      have hupd:({ items:=a }:U256).items.val=p.2.items.val.set e.val i7:=by simp [a_post]
      have hword:∀idx:ℕ,idx < 4 → word { items:=a } idx=if idx=e.val then i7.val else word p.2 idx:=fun idx hidx=>q127 hupd (by omega) idx hidx
      have hend1':iter1.end.val=3:=by rw [hend1];exact hend
      refine ⟨hend1',by omega,?_,?_,by omega⟩
      · intro j hj hj3
        by_cases hje:j=e.val
        · subst hje
          rw [hword e.val (by omega),if_pos rfl,hi7]
        · rw [hword j (by omega),if_neg hje]
          exact hlow j (by omega) hj3
      · intro j hj hj4
        rw [hword j hj4,if_neg (by omega)]
        exact hhigh j (by omega) hj4
    · rw [if_neg (show ¬p.1.start.val < p.1.end.val by omega)] at o_post
      obtain ⟨ho,hstart1⟩:=o_post;subst ho;change (ok (ControlFlow.done p.2))⦃_⦄;simp only [WP.spec_ok]
      constructor
      · exact hhigh 3 (by omega) (by norm_num)
      · intro i hi
        exact hlow i (by omega) hi
  · show iter.end.val=3∧iter.start.val ≤ 3∧(∀i:ℕ,i < iter.start.val → i < 3 → word w i=q143 s.val (word w i) (word w (i+1)))∧(∀i:ℕ,iter.start.val ≤ i → i < 4 → word w i=word w i)
    exact ⟨hend,by omega,fun i hi _=>by omega,fun i _ _=>rfl⟩
lemma q110 {x s:ℕ} (hs:s < 64):(x*2^s)%2^64+(x/2^(64-s))*2^64=x*2^s:=by
  set S:=2^s with hS
  set T:=2^(64-s) with hT
  have hST:S*T=2^64:=by
    rw [hS,hT,← pow_add];congr 1;omega
  have hdecomp:x=T*(x/T)+x%T:=(Nat.div_add_mod x T).symm;have hprod:x*S=(x/T)*2^64+(x%T)*S:=by
    conv_lhs=>rw [hdecomp]
    rw [add_mul]
    congr 1
    rw [mul_comm T (x/T),mul_assoc,mul_comm T S,hST]
  have hlt:(x%T)*S < 2^64:=by
    have h1:x%T < T:=Nat.mod_lt _ (by positivity)
    have h2:(x%T)*S < T*S:=(Nat.mul_lt_mul_right (by positivity:0 < S)).mpr h1
    rw [mul_comm T S,hST] at h2;exact h2
  have hmod:(x*S)%2^64=(x%T)*S:=by
    rw [hprod,add_comm,mul_comm (x/T) (2^64),Nat.add_mul_mod_self_left];exact Nat.mod_eq_of_lt hlt
  rw [hmod,hprod]
  ring
lemma q99 {w0 w1 w2 w3 s:ℕ} (hs:0 < s) (hs64:s < 64):(w0+w1*2^64+w2*2^128+w3*2^192)*2^s=((w0*2^s)%2^64+q136 s w1 w0*2^64+q136 s w2 w1*2^128+q136 s w3 w2*2^192)+(w3/2^(64-s))*2^256:=by
  have e0:=q110 (x:=w0) hs64;have e1:=q110 (x:=w1) hs64;have e2:=q110 (x:=w2) hs64;have e3:=q110 (x:=w3) hs64;simp only [q136];have e1':=congrArg (·*2^64) e1;have e2':=congrArg (·*2^128) e2;have e3':=congrArg (·*2^192) e3;simp only [add_mul] at e1' e2' e3';have hexpand:(w0+w1*2^64+w2*2^128+w3*2^192)*2^s=w0*2^s+(w1*2^s)*2^64+(w2*2^s)*2^128 +
      (w3*2^s)*2^192:=by ring
  omega
lemma q104 {w0 w1 w2 w3 s:ℕ} (hs:0 < s) (hs64:s < 64):w0+w1*2^64+w2*2^128+w3*2^192=2^s*(q143 s w0 w1+q143 s w1 w2*2^64+q143 s w2 w3*2^128+(w3/2^s)*2^192)+w0%2^s:=by
  set S:=2^s with hS
  set T:=2^(64-s) with hT
  have hST:S*T=2^64:=by
    rw [hS,hT,← pow_add];congr 1;omega
  have e0:w0=S*(w0/S)+w0%S:=by
    have h:=Nat.div_add_mod w0 S;omega
  have e1:w1=S*(w1/S)+w1%S:=by
    have h:=Nat.div_add_mod w1 S;omega
  have e2:w2=S*(w2/S)+w2%S:=by
    have h:=Nat.div_add_mod w2 S;omega
  have e3:w3=S*(w3/S)+w3%S:=by
    have h:=Nat.div_add_mod w3 S;omega
  have f0:S*q143 s w0 w1=S*(w0/S)+(w1%S)*2^64:=by
    simp only [q143,← hS,← hT];rw [mul_add,← mul_assoc,mul_comm S ((w1%S)),mul_assoc,hST]
  have f1:S*(q143 s w1 w2*2^64)=S*(w1/S)*2^64+(w2%S)*2^128:=by
    have h:S*q143 s w1 w2=S*(w1/S)+(w2%S)*2^64:=by
      simp only [q143,← hS,← hT];rw [mul_add,← mul_assoc,mul_comm S ((w2%S)),mul_assoc,hST]
    have h':=congrArg (·*2^64) h;simp only [add_mul] at h';have hassoc:S*(q143 s w1 w2*2^64)=(S*q143 s w1 w2)*2^64:=by
      ring
    rw [hassoc,h'];ring
  have f2:S*(q143 s w2 w3*2^128)=S*(w2/S)*2^128+(w3%S)*2^192:=by
    have h:S*q143 s w2 w3=S*(w2/S)+(w3%S)*2^64:=by
      simp only [q143,← hS,← hT];rw [mul_add,← mul_assoc,mul_comm S ((w3%S)),mul_assoc,hST]
    have h':=congrArg (·*2^128) h;simp only [add_mul] at h';have hassoc:S*(q143 s w2 w3*2^128)=(S*q143 s w2 w3)*2^128:=by
      ring
    rw [hassoc,h'];ring
  have e1':=congrArg (·*2^64) e1;have e2':=congrArg (·*2^128) e2;have e3':=congrArg (·*2^192) e3;simp only [add_mul] at e1' e2' e3';have hexpand:S*(q143 s w0 w1+q143 s w1 w2*2^64+q143 s w2 w3*2^128+(w3/S)*2^192)=S*q143 s w0 w1+S*(q143 s w1 w2*2^64) +
      S*(q143 s w2 w3*2^128)+S*((w3/S)*2^192):=by ring
  have hassoc3:S*((w3/S)*2^192)=(S*(w3/S))*2^192:=by ring
  omega
theorem q42 (w:U256) (s:U32) (hs:s.val < 64):math.u256_math.U256Muldiv.shift_left w s
     ⦃w'=>q148 w'=(q148 w*2^s.val)%2^256⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.shift_left;simp only [math.u256_math.NUM_WORDS,math.u256_math.U64_RESOLUTION];have hloop0:∀result:U256,math.u256_math.U256Muldiv.shift_left_loop0 s result
       ⦃p=>p.1=s∧p.2=result⦄:=fun result=>q6 s result hs
  by_cases hs0:s.val=0
  · step*
    simp [hs0]
    rw [result1_post,result_post];exact (Nat.mod_eq_of_lt (q117 w)).symm
  · have hspos:0 < s.val:=by omega
    have hloop1:∀(iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (result:U256),iter.iter.start.val=1 → iter.iter.end.val=4 → math.u256_math.U256Muldiv.shift_left_loop1 iter s result
         ⦃w'=>word w' 0=word result 0∧∀i:ℕ,1 ≤ i → i < 4 → word w' i=q136 s.val (word result i) (word result (i-1))⦄:=fun iter result h1 h2=>q8 s result hspos hs iter h1 h2
    step*
    rw [shift_amount1_post,result1_post,result_post]
    apply Aeneas.Std.WP.spec_bind
      (hloop1 iter w (by simp [iter_post]) (by simp [iter_post]))
    intro result2 result2_post
    step*
    obtain ⟨hw0,hwords⟩:=result2_post;have hw1:=hwords 1 (by norm_num) (by norm_num)
    have hw2:=hwords 2 (by norm_num) (by norm_num)
    have hw3:=hwords 3 (by norm_num) (by norm_num)
    simp only [Nat.reduceSub] at hw1 hw2 hw3;have hi2:i2.val=word w 0:=by
      have h1:i2.val=word result2 0:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',i2_post]
      rw [h1,hw0]
    have hi3:i3.val=(word w 0*2^s.val)%2^64:=by
      simp [i3_post,hi2,shift_amount1_post,Nat.shiftLeft_eq,U64.size,U64.numBits]
    have hval':q148 { items:=a }=(word w 0*2^s.val)%2^64+q136 s.val (word w 1) (word w 0)*2^64 +
        q136 s.val (word w 2) (word w 1)*2^128 +
        q136 s.val (word w 3) (word w 2)*2^192:=by
      have hword0:word { items:=a } 0=i3.val:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      have hword1:word { items:=a } 1=word result2 1:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      have hword2:word { items:=a } 2=word result2 2:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      have hword3:word { items:=a } 3=word result2 3:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      rw [q125,hword0,hword1,hword2,hword3,hi3,hw1,hw2,hw3]
    have heq:=q99 (w0:=word w 0) (w1:=word w 1)
      (w2:=word w 2) (w3:=word w 3) hspos hs
    conv_rhs=>rw [q125]
    have hlt:q148 { items:=a } < 2^256:=q117 _;rw [hval'] at hlt ⊢;omega
theorem q36 (w:U256) (s:U32) (hs:s.val < 64):math.u256_math.U256Muldiv.shift_right w s
     ⦃w'=>q148 w'=q148 w/2^s.val⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.shift_right;simp only [math.u256_math.NUM_WORDS,math.u256_math.U64_RESOLUTION];have hloop0:∀result:U256,math.u256_math.U256Muldiv.shift_right_loop0 s result
       ⦃p=>p.1=s∧p.2=result⦄:=fun result=>q4 s result hs
  by_cases hs0:s.val=0
  · step*
  · have hspos:0 < s.val:=by omega
    have hloop1:∀(iter:core.ops.range.Range Usize) (result:U256),iter.start.val=0 → iter.end.val=3 → math.u256_math.U256Muldiv.shift_right_loop1 iter s result
         ⦃w'=>word w' 3=word result 3∧∀i:ℕ,i < 3 → word w' i=q143 s.val (word result i) (word result (i+1))⦄:=fun iter result h1 h2=>q5 s result hspos hs iter h1 h2
    step*
    rw [shift_amount1_post,result1_post,result_post]
    apply Aeneas.Std.WP.spec_bind
      (hloop1 ⟨0#usize,i2⟩ w (by simp) (by simp [i2_post]))
    intro result2 result2_post
    step*
    obtain ⟨hw3,hwords⟩:=result2_post;have hw0:=hwords 0 (by norm_num)
    have hw1:=hwords 1 (by norm_num)
    have hw2:=hwords 2 (by norm_num)
    have hi3:i3.val=word w 3:=by
      have h1:i3.val=word result2 3:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',i3_post]
      rw [h1,hw3]
    have hi4:i4.val=word w 3/2^s.val:=by
      simp [i4_post,hi3,shift_amount1_post,Nat.shiftRight_eq_div_pow]
    have hval':q148 { items:=a }=q143 s.val (word w 0) (word w 1) +
        q143 s.val (word w 1) (word w 2)*2^64 +
        q143 s.val (word w 2) (word w 3)*2^128 +
        (word w 3/2^s.val)*2^192:=by
      have hword0:word { items:=a } 0=word result2 0:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      have hword1:word { items:=a } 1=word result2 1:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      have hword2:word { items:=a } 2=word result2 2:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      have hword3:word { items:=a } 3=i4.val:=by
        obtain ⟨a0,b0,c0,d0,hw'⟩:=q149 result2;simp [word,hw',a_post]
      rw [q125,hword0,hword1,hword2,hword3,hi4,hw0,hw1,hw2]
    have heq:=q104 (w0:=word w 0) (w1:=word w 1)
      (w2:=word w 2) (w3:=word w 3) hspos hs
    rw [← hval'] at heq
    conv_rhs=>rw [q125]
    have hS:0 < 2^s.val:=by positivity
    have hmod:word w 0%2^s.val < 2^s.val:=Nat.mod_lt _ hS
    symm
    apply Nat.div_eq_of_lt_le
    · have hcomm:q148 { items:=a }*2^s.val=2^s.val*q148 { items:=a }:=by ring
      omega
    · have:(q148 { items:=a }+1)*2^s.val=2^s.val*q148 { items:=a }+2^s.val:=by ring
      omega
lemma q115 (a b:ℕ):2^(64*(a+b))=2^(64*a)*2^(64*b):=by
  rw [← pow_add]
  congr 1
  ring
lemma q98 (a:ℕ):2^(64*(a+1))=2^(64*a)*2^64:=by
  rw [q115]
lemma q47 {x A B:ℕ} (hA:0 < A) (hB:0 < B):x%(A*B)=x%A+((x/A)%B)*A:=by
  have h1:x=A*(x/A)+x%A:=(Nat.div_add_mod x A).symm;have h2:x/A=B*((x/A)/B)+(x/A)%B:=(Nat.div_add_mod (x/A) B).symm;have h3:(x/A)/B=x/(A*B):=Nat.div_div_eq_div_mul x A B;have hlt:x%A+((x/A)%B)*A < A*B:=by
    have ha:x%A < A:=Nat.mod_lt _ hA;have hb:(x/A)%B < B:=Nat.mod_lt _ hB;have hb2:((x/A)%B)*A ≤ (B-1)*A:=Nat.mul_le_mul_right A (by omega)
    have hAB:(B-1)*A+A=A*B:=by
      cases B with
      | zero=>omega
      | succ b=>simp only [Nat.add_sub_cancel];ring
    omega
  have heq:x=(x/(A*B))*(A*B)+(x%A+((x/A)%B)*A):=by
    rw [h3] at h2;rw [h2] at h1;have hexp:A*(B*(x/(A*B))+(x/A)%B)=(x/(A*B))*(A*B)+((x/A)%B)*A:=by ring
    omega
  conv_lhs=>rw [heq]
  rw [mul_comm (x/(A*B)) (A*B),add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
lemma q96 (V i:ℕ):V%2^(64*(i+1))=V%2^(64*i)+((V/2^(64*i))%2^64)*2^(64*i):=by
  rw [q98];exact q47 (by positivity) (by positivity)
theorem q16 (d1 qhat rhat d1_2 cmp1 cmp2:U128) (H V d0 vtop v2 u:ℕ) (hd1:d1.val=vtop) (hd12:d1_2.val=v2) (hvtop:2^63 ≤ vtop) (hvtopB:vtop < 2^64) (hv2:v2 < 2^64) (hu:u < 2^64) (hq:qhat.val ≤ 2^64+1) (hd0:d0=vtop*qhat.val+rhat.val) (hr:rhat.val < vtop) (hcmp1:cmp1.val=rhat.val*2^64+u) (hcmp2:cmp2.val=(qhat.val*v2)%2^128) (hH:H < (qhat.val+1)*V) (hHV:H < 2^64*V) (hV:0 < V) (htest:∀q r:ℕ,d0=vtop*q+r → q*v2 > r*2^64+u → H < q*V):math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2⦃q=>q.val ≤ 2^64∧H < (q.val+1)*V∧∃r:ℕ,d0=vtop*q.val+r∧r < 2^64+vtop∧((q.val < 2^64∧q.val*v2 ≤ r*2^64+u)∨2^64 ≤ r)⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.div_loop_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:U128 × U128 × U128 × U128=>s.1.val)
    (inv:=fun s=>d0=vtop*s.1.val+s.2.1.val∧s.2.1.val < 2^64∧s.2.2.1.val=s.2.1.val*2^64+u∧s.2.2.2.val=(s.1.val*v2)%2^128∧s.1.val ≤ 2^64+1∧H < (s.1.val+1)*V)
    (post:=fun q:U128=>q.val ≤ 2^64∧H < (q.val+1)*V∧∃r:ℕ,d0=vtop*q.val+r∧r < 2^64+vtop∧((q.val < 2^64∧q.val*v2 ≤ r*2^64+u)∨2^64 ≤ r))
    (body:=fun s=>math.u256_math.div_loop_loop0.body d1 d1_2 s.1 s.2.1 s.2.2.1 s.2.2.2)
    (x:=(qhat,rhat,cmp1,cmp2))
  · intro s hinv
    obtain ⟨q,r,c1,c2⟩:=s;obtain ⟨hd0',hrB,hc1,hc2,hqB,hH'⟩:=hinv;simp only [] at hd0' hrB hc1 hc2 hqB hH' ⊢;unfold math.u256_math.div_loop_loop0.body
    step
    have hi_val:i.val=q.val/2^64:=i_post
    by_cases hqge:2^64 ≤ q.val
    · have hi_ne:(i != 0#u64)=true:=by
        simp only [bne_iff_ne,ne_eq];intro hcon;have:i.val=0:=by rw [hcon];rfl
        omega
      rw [if_pos hi_ne];have hq1:1 ≤ q.val:=by omega
      have hr1lt:r.val+vtop < 2^128:=by omega
      step*
      · have hqhat1:qhat1.val=q.val-1:=by simp [qhat1_post]
        have hrhat1:rhat1.val=r.val+vtop:=by
          rw [rhat1_post,hd1]
        have hd0'':d0=vtop*qhat1.val+rhat1.val:=by
          have hmul:vtop*q.val=vtop*qhat1.val+vtop:=by
            have hqq:q.val=qhat1.val+1:=by omega
            rw [hqq];ring
          omega
        have hHq:H < (qhat1.val+1)*V:=by
          have hle:2^64*V ≤ q.val*V:=Nat.mul_le_mul_right V hqge;have hqq:qhat1.val+1=q.val:=by omega
          rw [hqq];omega
        have hrge:2^64 ≤ rhat1.val:=by
          by_contra hcon
          push_neg at hcon
          have hi1z:i1.val=0:=by omega
          simp_all
        exact ⟨by omega,hHq,rhat1.val,hd0'',by omega,Or.inr hrge⟩
      · have hlt:q.val*v2 < 2^128:=by
          have h1:q.val*v2 ≤ (2^64+1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
          have h2:(2^64+1)*(2^64-1) < 2^128:=by norm_num
          omega
        have hle:v2 ≤ c2.val:=by
          rw [hc2,Nat.mod_eq_of_lt hlt];exact Nat.le_mul_of_pos_left v2 (by omega)
        omega
      · have hqhat1:qhat1.val=q.val-1:=by simp [qhat1_post]
        have hrhat1:rhat1.val=r.val+vtop:=by
          rw [rhat1_post,hd1]
        have hd0'':d0=vtop*qhat1.val+rhat1.val:=by
          have hmul:vtop*q.val=vtop*qhat1.val+vtop:=by
            have hqq:q.val=qhat1.val+1:=by omega
            rw [hqq];ring
          omega
        have hHq:H < (qhat1.val+1)*V:=by
          have hle:2^64*V ≤ q.val*V:=Nat.mul_le_mul_right V hqge;have hqq:qhat1.val+1=q.val:=by omega
          rw [hqq];omega
        have hrlt:rhat1.val < 2^64:=by
          by_contra hcon
          push_neg at hcon
          have hi1ne:i1.val ≠ 0:=by omega
          simp_all
        have hcmp11:cmp11.val=rhat1.val*2^64+u:=by
          have h1:i2.val=rhat1.val%2^64:=i2_post;have h2:i3.val=c1.val%2^64:=i3_post;rw [cmp11_post,h1,h2,hc1];have e1:rhat1.val%2^64=rhat1.val:=Nat.mod_eq_of_lt hrlt;have e2:(r.val*2^64+u)%2^64=u:=by
            rw [add_comm,mul_comm r.val (2^64),Nat.add_mul_mod_self_left];exact Nat.mod_eq_of_lt hu
          rw [e1,e2]
        have hcmp21:cmp21.val=(qhat1.val*v2)%2^128:=by
          have h1:cmp21.val=c2.val-v2:=by
            rw [cmp21_post,hd12]
          rw [h1,hc2];have hmul:q.val*v2=qhat1.val*v2+v2:=by
            have hqq:q.val=qhat1.val+1:=by omega
            rw [hqq];ring
          have hlt:q.val*v2 < 2^128:=by
            have hb:q.val*v2 ≤ (2^64+1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
            have h2:(2^64+1)*(2^64-1) < 2^128:=by norm_num
            omega
          have hle:qhat1.val*v2 ≤ q.val*v2:=Nat.mul_le_mul_right v2 (by omega)
          omega
        refine ⟨hd0'',by omega,hcmp11,hcmp21,by omega,hHq,by omega⟩
    · have hqB':q.val < 2^64:=by omega
      have hi_eq:¬((i != 0#u64)=true):=by
        simp only [bne_iff_ne,ne_eq,not_not]
        apply UScalar.eq_of_val_eq
        simp [hi_val]
        omega
      rw [if_neg hi_eq]
      by_cases hcmp:c1.val < c2.val
      · have hgt:c2 > c1:=by scalar_tac
        rw [if_pos hgt];have hq1:1 ≤ q.val:=by
          by_contra hcon
          push_neg at hcon
          interval_cases h:q.val
          simp [hc2] at hcmp
        have hr1lt:r.val+vtop < 2^128:=by omega
        have htest':q.val*v2 > r.val*2^64+u:=by
          have hmod:(q.val*v2)%2^128=q.val*v2:=by
            apply Nat.mod_eq_of_lt
            have h1:q.val*v2 ≤ (2^64-1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
            have h2:(2^64-1)*(2^64-1) < 2^128:=by norm_num
            omega
          omega
        have hHq0:H < q.val*V:=htest q.val r.val hd0' htest'
        step*
        · have hqhat1:qhat1.val=q.val-1:=by simp [qhat1_post]
          have hrhat1:rhat1.val=r.val+vtop:=by
            rw [rhat1_post,hd1]
          have hd0'':d0=vtop*qhat1.val+rhat1.val:=by
            have hmul:vtop*q.val=vtop*qhat1.val+vtop:=by
              have hqq:q.val=qhat1.val+1:=by omega
              rw [hqq];ring
            omega
          have hHq:H < (qhat1.val+1)*V:=by
            have hqq:qhat1.val+1=q.val:=by omega
            rw [hqq];exact hHq0
          have hrge:2^64 ≤ rhat1.val:=by
            by_contra hcon
            push_neg at hcon
            have hi1z:i1.val=0:=by omega
            simp_all
          exact ⟨by omega,hHq,rhat1.val,hd0'',by omega,Or.inr hrge⟩
        · have hlt:q.val*v2 < 2^128:=by
            have h1:q.val*v2 ≤ (2^64+1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
            have h2:(2^64+1)*(2^64-1) < 2^128:=by norm_num
            omega
          have hle:v2 ≤ c2.val:=by
            rw [hc2,Nat.mod_eq_of_lt hlt];exact Nat.le_mul_of_pos_left v2 (by omega)
          omega
        · have hqhat1:qhat1.val=q.val-1:=by simp [qhat1_post]
          have hrhat1:rhat1.val=r.val+vtop:=by
            rw [rhat1_post,hd1]
          have hd0'':d0=vtop*qhat1.val+rhat1.val:=by
            have hmul:vtop*q.val=vtop*qhat1.val+vtop:=by
              have hqq:q.val=qhat1.val+1:=by omega
              rw [hqq];ring
            omega
          have hHq:H < (qhat1.val+1)*V:=by
            have hqq:qhat1.val+1=q.val:=by omega
            rw [hqq];exact hHq0
          have hrlt:rhat1.val < 2^64:=by
            by_contra hcon
            push_neg at hcon
            have hi1ne:i1.val ≠ 0:=by omega
            simp_all
          have hcmp11:cmp11.val=rhat1.val*2^64+u:=by
            have h1:i2.val=rhat1.val%2^64:=i2_post;have h2:i3.val=c1.val%2^64:=i3_post;rw [cmp11_post,h1,h2,hc1];have e1:rhat1.val%2^64=rhat1.val:=Nat.mod_eq_of_lt hrlt;have e2:(r.val*2^64+u)%2^64=u:=by
              rw [add_comm,mul_comm r.val (2^64),Nat.add_mul_mod_self_left];exact Nat.mod_eq_of_lt hu
            rw [e1,e2]
          have hcmp21:cmp21.val=(qhat1.val*v2)%2^128:=by
            have h1:cmp21.val=c2.val-v2:=by
              rw [cmp21_post,hd12]
            rw [h1,hc2];have hmul:q.val*v2=qhat1.val*v2+v2:=by
              have hqq:q.val=qhat1.val+1:=by omega
              rw [hqq];ring
            have hlt:q.val*v2 < 2^128:=by
              have hb:q.val*v2 ≤ (2^64+1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
              have h2:(2^64+1)*(2^64-1) < 2^128:=by norm_num
              omega
            have hle:qhat1.val*v2 ≤ q.val*v2:=Nat.mul_le_mul_right v2 (by omega)
            omega
          refine ⟨hd0'',by omega,hcmp11,hcmp21,by omega,hHq,by omega⟩
      · have hgt:¬(c2 > c1):=by scalar_tac
        rw [if_neg hgt];simp only [WP.spec_ok]
        refine ⟨by omega,hH',r.val,hd0',by omega,Or.inl ⟨hqB',?_⟩⟩
        have hmod:(q.val*v2)%2^128=q.val*v2:=by
          apply Nat.mod_eq_of_lt
          have h1:q.val*v2 ≤ (2^64-1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
          have h2:(2^64-1)*(2^64-1) < 2^128:=by norm_num
          omega
        omega
  · show d0=vtop*qhat.val+rhat.val∧rhat.val < 2^64∧cmp1.val=rhat.val*2^64+u∧cmp2.val=(qhat.val*v2)%2^128∧qhat.val ≤ 2^64+1∧H < (qhat.val+1)*V
    exact ⟨hd0,by omega,hcmp1,hcmp2,hq,hH⟩
theorem q18 (index:Usize) (j t:ℕ) (hj:index.val=j) (dividend divisor:U256) (qhat:U128) (hq:qhat.val < 2^64) (hjt:j+t ≤ 4) (iter:core.ops.range.Range Usize) (hstart:iter.start.val=0) (hend:iter.end.val=t):math.u256_math.div_loop_loop1 iter index dividend divisor qhat 0#u128
     ⦃p=>∃K:ℕ,K ≤ qhat.val∧K < 2^64∧q148 p.1+qhat.val*(q148 divisor%2^(64*t))*2^(64*j)=q148 dividend+K*2^(64*(j+t))∧p.2.val=K∧∀idx:ℕ,idx < 4 → idx < j∨j+t ≤ idx → word p.1 idx=word dividend idx⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.div_loop_loop1
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.ops.range.Range Usize × U256 × U128=>t-s.1.start.val)
    (inv:=fun s=>s.1.end.val=t∧s.1.start.val ≤ t∧∃K:ℕ,K ≤ qhat.val∧K < 2^64∧q148 s.2.1+qhat.val*(q148 divisor%2^(64*s.1.start.val))*2^(64*j)=q148 dividend+K*2^(64*(j+s.1.start.val))∧s.2.2.val=K∧∀idx:ℕ,idx < 4 → idx < j∨j+s.1.start.val ≤ idx → word s.2.1 idx=word dividend idx)
    (post:=fun p:U256 × U128=>∃K:ℕ,K ≤ qhat.val∧K < 2^64∧q148 p.1+qhat.val*(q148 divisor%2^(64*t))*2^(64*j)=q148 dividend+K*2^(64*(j+t))∧p.2.val=K∧∀idx:ℕ,idx < 4 → idx < j∨j+t ≤ idx → word p.1 idx=word dividend idx)
    (body:=fun s=>math.u256_math.div_loop_loop1.body index divisor qhat s.1 s.2.1 s.2.2)
    (x:=(iter,dividend,0#u128))
  · intro s hinv
    obtain ⟨it,cur,k⟩:=s;obtain ⟨hend',hi_le,K,hKq,hKB,heq,hk,hwords⟩:=hinv;simp only [] at hend' hi_le heq hk hwords ⊢
    set i:=it.start.val with hi_def
    unfold math.u256_math.div_loop_loop1.body
    apply Aeneas.Std.WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec it)
    intro ⟨o,iter1⟩ o_post;obtain ⟨o_post,hend1⟩:=o_post
    by_cases hit:i < t
    · rw [if_pos (show it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho,hstart1⟩:=o_post;subst ho;have hiter_start:iter1.start.val=i+1:=hstart1;have hiter_end:iter1.end.val=t:=by rw [hend1];exact hend'
      set a:=word cur (j+i) with ha_def
      set v:=word divisor i with hv_def
      have haB:a < 2^64:=q135 cur (j+i) (by omega)
      have hvB:v < 2^64:=q135 divisor i (by omega)
      step*
      · simp [math.u256_math.U64_RESOLUTION]
      step*
      · simp [math.u256_math.U64_RESOLUTION]
      have hi1v:i1.val=v:=i1_post;have hp:p.val=qhat.val*v:=by rw [p_post,hi1v]
      have hi2:i2.val=j+i:=by
        have h:=i2_post;simp [hj] at h ⊢;omega
      have hi3:i3.val=a:=by rw [i3_post,hi2]
      have hi4:i4.val=(a+2^128-k.val)%2^128:=by
        have hkB:k.val < 2^64:=by omega
        simp [i4_post,hi3,U128.size,U128.numBits]
        omega
      have hi5:i5.val=p.val%2^64:=i5_post;have ht_val:t.val=((a+2^128-k.val)%2^128+2^128-p.val%2^64)%2^128:=by
        have hi5B:i5.val < 2^64:=by omega
        simp [t_post,hi4,hi5,U128.size,U128.numBits]
        omega
      have hi6:i6.val=t.val%2^64:=i6_post;have hup_val:=dividend1_post;have hup_words:=dividend1_post1;have hup_word:=dividend1_post2;rw [hi2] at hup_val hup_words hup_word;have hi7:i7.val=p.val/2^64:=by
        simp [i7_post,math.u256_math.U64_RESOLUTION,Nat.shiftRight_eq_div_pow]
      have hi8:i8.val=i7.val%2^64:=by simp [i8_post]
      have hi9:i9.val=t.val/2^64:=by
        simp [i9_post,math.u256_math.U64_RESOLUTION,Nat.shiftRight_eq_div_pow]
      have hi10:i10.val=i9.val%2^64:=by simp [i10_post]
      have hi11:i11.val=(i8.val+2^64-i10.val)%2^64:=by
        have hi8B:i8.val < 2^64:=by omega
        have hi10B:i10.val < 2^64:=by omega
        simp [i11_post,U64.size,U64.numBits]
        omega
      have hk1:k1.val=i11.val:=by simp [k1_post]
      have hpp_bound:p.val+qhat.val ≤ qhat.val*2^64:=by
        rw [hp];have h1:qhat.val*(v+1) ≤ qhat.val*2^64:=Nat.mul_le_mul_left _ (by omega)
        have h2:qhat.val*(v+1)=qhat.val*v+qhat.val:=by ring
        omega
      have hex:∃K':ℕ,K' ≤ qhat.val∧K+i6.val+p.val=a+K'*2^64∧k1.val=K':=by
        have hpB:p.val < 2^128:=by
          rw [hp];have h1:qhat.val*v ≤ 2^64*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
          have h2:2^64*(2^64-1) < 2^128:=by norm_num
          omega
        have hk_cases:k.val=K∨(K=2^64∧k.val=0):=by omega
        have hp_decomp:p.val=(p.val/2^64)*2^64+p.val%2^64:=by
          have h:=Nat.div_add_mod p.val (2^64);omega
        have ht_decomp:t.val=(t.val/2^64)*2^64+t.val%2^64:=by
          have h:=Nat.div_add_mod t.val (2^64);omega
        have ht_cases:t.val=i6.val∨t.val=i6.val+(2^64-1)*2^64∨t.val=i6.val+(2^64-2)*2^64:=by omega
        have hp_hi:p.val/2^64 < 2^64:=by omega
        refine ⟨k1.val,by omega,by omega,rfl⟩
      obtain ⟨K',hK'q,hK'eq,hk1'⟩:=hex
      refine ⟨hiter_end,by omega,⟨K',hK'q,by omega,?_,hk1',?_⟩,by omega⟩
      · have hV:q148 divisor%2^(64*(i+1))=q148 divisor%2^(64*i)+v*2^(64*i):=by
          rw [q96];have hv_eq:v=(q148 divisor/2^(64*i))%2^64:=by
            rw [hv_def,q41 divisor i (by omega)]
          rw [hv_eq]
        have hterm:qhat.val*(q148 divisor%2^(64*(i+1)))*2^(64*j)=qhat.val*(q148 divisor%2^(64*i))*2^(64*j) +
            p.val*2^(64*(j+i)):=by
          rw [hV,hp,q115 j i]
          ring
        have hKscaled:a*2^(64*(j+i))+K'*2^(64*(j+(i+1)))=(K+i6.val+p.val)*2^(64*(j+i)):=by
          have hpow:2^(64*(j+(i+1)))=2^(64*(j+i))*2^64:=by
            have hji:j+(i+1)=(j+i)+1:=by ring
            rw [hji,q98]
          rw [hpow];have hfactor:a*2^(64*(j+i))+K'*(2^(64*(j+i))*2^64)=(a+K'*2^64)*2^(64*(j+i)):=by ring
          rw [hfactor,← hK'eq]
        rw [hiter_start];rw [← ha_def] at hup_val;have hexpand:(K+i6.val+p.val)*2^(64*(j+i))=K*2^(64*(j+i))+i6.val*2^(64*(j+i)) +
            p.val*2^(64*(j+i)):=by ring
        omega
      · intro idx hidx hidx2
        by_cases hidx_eq:idx=j+i
        · subst hidx_eq
          omega
        · rw [hup_words idx hidx (by omega)]
          exact hwords idx hidx (by omega)
    · rw [if_neg (show ¬it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho,hstart1⟩:=o_post;subst ho;change (ok (ControlFlow.done (cur,k)))⦃_⦄;simp only [WP.spec_ok];have hit_eq:i=t:=by omega
      refine ⟨K,hKq,hKB,?_,hk,?_⟩
      · rw [← hit_eq]
        exact heq
      · intro idx hidx hidx2
        exact hwords idx hidx (by omega)
  · show iter.end.val=t∧iter.start.val ≤ t∧∃K:ℕ,K ≤ qhat.val∧K < 2^64∧q148 dividend+qhat.val*(q148 divisor%2^(64*iter.start.val)) *
            2^(64*j)=q148 dividend+K*2^(64*(j+iter.start.val))∧(0#u128).val=K∧∀idx:ℕ,idx < 4 → idx < j∨j+iter.start.val ≤ idx → word dividend idx=word dividend idx
    refine ⟨hend,by omega,⟨0,by omega,by norm_num,?_,rfl,fun idx _ _=>rfl⟩⟩
    rw [hstart];simp only [Nat.mul_zero,pow_zero,Nat.mod_one,mul_zero,add_zero,zero_mul]
theorem q14 (index:Usize) (j t:ℕ) (hj:index.val=j) (dividend divisor:U256) (t0:U128) (hjt:j+t ≤ 4) (iter:core.ops.range.Range Usize) (hstart:iter.start.val=0) (hend:iter.end.val=t):math.u256_math.div_loop_loop2 iter index dividend divisor 0#u128 t0
     ⦃p=>∃c:ℕ,c ≤ 1∧q148 p.1+c*2^(64*(j+t))=q148 dividend+(q148 divisor%2^(64*t))*2^(64*j)∧p.2.val=c∧∀idx:ℕ,idx < 4 → idx < j∨j+t ≤ idx → word p.1 idx=word dividend idx⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.div_loop_loop2
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.ops.range.Range Usize × U256 × U128 × U128=>t-s.1.start.val)
    (inv:=fun s=>s.1.end.val=t∧s.1.start.val ≤ t∧∃c:ℕ,c ≤ 1∧q148 s.2.1+c*2^(64*(j+s.1.start.val))=q148 dividend+(q148 divisor%2^(64*s.1.start.val))*2^(64*j)∧s.2.2.1.val=c∧∀idx:ℕ,idx < 4 → idx < j∨j+s.1.start.val ≤ idx → word s.2.1 idx=word dividend idx)
    (post:=fun p:U256 × U128=>∃c:ℕ,c ≤ 1∧q148 p.1+c*2^(64*(j+t))=q148 dividend+(q148 divisor%2^(64*t))*2^(64*j)∧p.2.val=c∧∀idx:ℕ,idx < 4 → idx < j∨j+t ≤ idx → word p.1 idx=word dividend idx)
    (body:=fun s=>math.u256_math.div_loop_loop2.body index divisor s.1 s.2.1 s.2.2.1 s.2.2.2)
    (x:=(iter,dividend,0#u128,t0))
  · intro s hinv
    obtain ⟨it,cur,k,tt⟩:=s;obtain ⟨hend',hi_le,c,hc1,heq,hk,hwords⟩:=hinv;simp only [] at hend' hi_le heq hk hwords ⊢
    set i:=it.start.val with hi_def
    unfold math.u256_math.div_loop_loop2.body
    apply Aeneas.Std.WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec it)
    intro ⟨o,iter1⟩ o_post;obtain ⟨o_post,hend1⟩:=o_post
    by_cases hit:i < t
    · rw [if_pos (show it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho,hstart1⟩:=o_post;subst ho;have hiter_start:iter1.start.val=i+1:=hstart1;have hiter_end:iter1.end.val=t:=by rw [hend1];exact hend'
      set a:=word cur (j+i) with ha_def
      set v:=word divisor i with hv_def
      have haB:a < 2^64:=q135 cur (j+i) (by omega)
      have hvB:v < 2^64:=q135 divisor i (by omega)
      step*
      · simp [math.u256_math.U64_RESOLUTION]
      have hi1v:i1.val=j+i:=by
        have h:=i1_post;simp [hj] at h ⊢;omega
      have hi2:i2.val=a:=by rw [i2_post,hi1v]
      have hi3:i3.val=v:=i3_post;have hi4:i4.val=(a+v)%2^128:=by
        simp [i4_post,hi2,hi3,U128.size,U128.numBits]
      have ht1:t1.val=a+v+c:=by
        have h1:t1.val=(i4.val+k.val)%2^128:=by
          simp [t1_post,U128.size,U128.numBits]
        rw [h1,hi4,hk];have h2:(a+v)%2^128=a+v:=Nat.mod_eq_of_lt (by omega)
        rw [h2];exact Nat.mod_eq_of_lt (by omega)
      have hi5:i5.val=t1.val%2^64:=i5_post;have hup_val:=dividend1_post;have hup_words:=dividend1_post1;have hup_word:=dividend1_post2;rw [hi1v] at hup_val hup_words hup_word;have hk1:k1.val=t1.val/2^64:=by
        simp [k1_post,math.u256_math.U64_RESOLUTION,Nat.shiftRight_eq_div_pow]
      set c':=(a+v+c)/2^64 with hc'_def
      have hc'1:c' ≤ 1:=by
        rw [hc'_def];omega
      refine ⟨hiter_end,by omega,⟨c',hc'1,?_,by rw [hk1,ht1],?_⟩,by omega⟩
      · have hV:q148 divisor%2^(64*(i+1))=q148 divisor%2^(64*i)+v*2^(64*i):=by
          rw [q96];have hv_eq:v=(q148 divisor/2^(64*i))%2^64:=by
            rw [hv_def,q41 divisor i (by omega)]
          rw [hv_eq]
        have hterm:(q148 divisor%2^(64*(i+1)))*2^(64*j)=(q148 divisor%2^(64*i))*2^(64*j)+v*2^(64*(j+i)):=by
          rw [hV,q115 j i]
          ring
        have hscaled:i5.val*2^(64*(j+i))+c'*2^(64*(j+(i+1)))=(a+v+c)*2^(64*(j+i)):=by
          have hpow:2^(64*(j+(i+1)))=2^(64*(j+i))*2^64:=by
            have hji:j+(i+1)=(j+i)+1:=by ring
            rw [hji,q98]
          rw [hpow,hi5,ht1,hc'_def];have hdm:=Nat.mod_add_div (a+v+c) (2^64);have hmul:=congrArg (·*2^(64*(j+i))) hdm;simp only [add_mul] at hmul;have hassoc:((a+v+c)/2^64)*(2^(64*(j+i))*2^64)=(((a+v+c)/2^64)*2^64)*2^(64*(j+i)):=by ring
          rw [hassoc];have hcomm:((a+v+c)/2^64)*2^64*2^(64*(j+i))=2^64*((a+v+c)/2^64)*2^(64*(j+i)):=by ring
          have hexpand:(a+v+c)*2^(64*(j+i))=a*2^(64*(j+i))+v*2^(64*(j+i))+c*2^(64*(j+i)):=by ring
          omega
        rw [hiter_start];rw [← ha_def] at hup_val;have hexpand:(a+v+c)*2^(64*(j+i))=a*2^(64*(j+i))+v*2^(64*(j+i))+c*2^(64*(j+i)):=by ring
        omega
      · intro idx hidx hidx2
        by_cases hidx_eq:idx=j+i
        · subst hidx_eq
          omega
        · rw [hup_words idx hidx (by omega)]
          exact hwords idx hidx (by omega)
    · rw [if_neg (show ¬it.start.val < it.end.val by omega)] at o_post
      obtain ⟨ho,hstart1⟩:=o_post;subst ho;change (ok (ControlFlow.done (cur,k)))⦃_⦄;simp only [WP.spec_ok];have hit_eq:i=t:=by omega
      refine ⟨c,hc1,?_,hk,?_⟩
      · rw [← hit_eq]
        exact heq
      · intro idx hidx hidx2
        exact hwords idx hidx (by omega)
  · show iter.end.val=t∧iter.start.val ≤ t∧∃c:ℕ,c ≤ 1∧q148 dividend+c*2^(64*(j+iter.start.val))=q148 dividend+(q148 divisor%2^(64*iter.start.val))*2^(64*j)∧(0#u128).val=c∧∀idx:ℕ,idx < 4 → idx < j∨j+iter.start.val ≤ idx → word dividend idx=word dividend idx
    refine ⟨hend,by omega,⟨0,by norm_num,?_,rfl,fun idx _ _=>rfl⟩⟩
    rw [hstart];simp only [Nat.mul_zero,pow_zero,Nat.mod_one,mul_zero,add_zero,zero_mul]
lemma q45 (A C Vv wjv kv qv k1v:ℕ) (hA:A=C*Vv+kv) (hdmv:kv*2^64+wjv=Vv*qv+k1v):A*2^64+wjv=(C*2^64+qv)*Vv+k1v:=by
  calc A*2^64+wjv=C*Vv*2^64+(kv*2^64+wjv):=by
        rw [hA];ring
    _=C*Vv*2^64+(Vv*qv+k1v):=by rw [hdmv]
    _=(C*2^64+qv)*Vv+k1v:=by ring
set_option maxRecDepth 8192 in
theorem q59 (dividend divisor quotient:U256) (e:ℕ) (hV:0 < word divisor 0) (hVlt:word divisor 0 < 2^64) (hN:q148 dividend < 2^(64*e)) (he:e ≤ 4) (hQval:q148 quotient=0) (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val=e):math.u256_math.U256Muldiv.div_loop0 iter divisor dividend quotient 0#u128
     ⦃p=>q148 dividend=q148 p.1*word divisor 0+p.2.val∧p.2.val < word divisor 0⦄:=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.div_loop0
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 × U128=>s.1.iter.end.val)
    (inv:=fun s=>s.1.iter.start.val=0∧s.1.iter.end.val ≤ e∧q148 dividend/2^(64*s.1.iter.end.val)=(q148 s.2.1/2^(64*s.1.iter.end.val))*word divisor 0+s.2.2.val∧s.2.2.val < word divisor 0∧q148 s.2.1%2^(64*s.1.iter.end.val)=0)
    (post:=fun p:U256 × U128=>q148 dividend=q148 p.1*word divisor 0+p.2.val∧p.2.val < word divisor 0)
    (body:=fun s=>math.u256_math.U256Muldiv.div_loop0.body divisor dividend s.1 s.2.1 s.2.2)
    (x:=(iter,quotient,0#u128))
  · intro s hinv
    obtain ⟨it,quo,k⟩:=s;obtain ⟨hstart',he_le,heq,hkV,hQmod⟩:=hinv;simp only [] at hstart' he_le heq hkV hQmod ⊢
    set e':=it.iter.end.val with he'_def
    unfold math.u256_math.U256Muldiv.div_loop0.body
    apply Aeneas.Std.WP.spec_bind (q17 it)
    intro ⟨o,iter1⟩ o_post
    by_cases he'pos:0 < e'
    · rw [if_pos (show it.iter.start.val < it.iter.end.val by omega)] at o_post
      obtain ⟨j,hoj,hjval,hiter⟩:=o_post;subst hoj;have hj:j.val=e'-1:=hjval;have hj4:j.val < 4:=by omega
      step*
      · have hd2:d2.val=word divisor 0:=d2_post
        have hq_val:q.val=d1.val/word divisor 0:=by
          simp [q_post,hd2]
        have hd1B:d1.val < 2^128:=by scalar_tac
        have hle:word divisor 0*q.val ≤ d1.val:=by
          rw [hq_val];exact Nat.mul_div_le _ _
        have hmax:U128.max=2^128-1:=by simp [U128.max,U128.numBits]
        have hr_eq:d2.val*q.val=word divisor 0*q.val:=by rw [hd2]
        omega
      step*
      · have hd2:d2.val=word divisor 0:=d2_post
        have hq_val:q.val=d1.val/word divisor 0:=by
          simp [q_post,hd2]
        have hle:word divisor 0*q.val ≤ d1.val:=by
          rw [hq_val];exact Nat.mul_div_le _ _
        have hi2:i2.val=word divisor 0*q.val:=by
          simp [i2_post,hd2]
        omega
      set V:=word divisor 0 with hV_def
      set wj:=word dividend j.val with hwj_def
      have hwjB:wj < 2^64:=q135 dividend j.val hj4;have hi_val:i.val=k.val%2^64:=i_post;have hik:i.val=k.val:=by
        rw [hi_val];exact Nat.mod_eq_of_lt (by omega)
      have hi1:i1.val=wj:=by rw [i1_post]
      have hd1:d1.val=k.val*2^64+wj:=by
        rw [d1_post,hik,hi1]
      have hd2:d2.val=V:=by rw [d2_post]
      have hq_val:q.val=d1.val/V:=by
        simp [q_post,hd2]
      have hqB:q.val < 2^64:=by
        rw [hq_val,hd1]
        apply Nat.div_lt_of_lt_mul
        have h1:k.val*2^64+wj < V*2^64:=by
          have h2:(k.val+1)*2^64 ≤ V*2^64:=Nat.mul_le_mul_right _ (by omega)
          have h3:(k.val+1)*2^64=k.val*2^64+2^64:=by ring
          omega
        have h4:V*2^64=2^64*V:=by ring
        omega
      have hk1:k1.val=d1.val-V*q.val:=by
        have h1:k1.val=d1.val-i2.val:=by
          simp [k1_post]
        have h2:i2.val=V*q.val:=by
          simp [i2_post,hd2]
        omega
      have hk1V:k1.val < V:=by
        rw [hk1,hq_val];have h:=Nat.div_add_mod d1.val V;have hmod:d1.val%V < V:=Nat.mod_lt _ hV;omega
      have hi3:i3.val=q.val:=by
        rw [i3_post];exact Nat.mod_eq_of_lt hqB
      have hup_val:=quotient1_post;have hup_words:=quotient1_post1;have hup_word:=quotient1_post2;have hword_qo:word quo j.val=0:=by
        have h1:word quo j.val=q148 quo/2^(64*j.val)%2^64:=q41 quo j.val hj4;have h2:q148 quo/2^(64*j.val)%2^64=0:=by
          have h3:q148 quo=(q148 quo/2^(64*e'))*2^(64*e'):=by
            have h:=Nat.div_add_mod (q148 quo) (2^(64*e'));have hcomm:(q148 quo/2^(64*e'))*2^(64*e')=2^(64*e')*(q148 quo/2^(64*e')):=by ring
            omega
          have h4:2^(64*e')=2^(64*j.val)*2^64:=by
            have:e'=j.val+1:=by omega
            rw [this,q98]
          rw [h3]
          nth_rewrite 2 [h4]
          have h5:(q148 quo/2^(64*e'))*(2^(64*j.val)*2^64)=((q148 quo/2^(64*e'))*2^64)*2^(64*j.val):=by ring
          rw [h5,Nat.mul_div_cancel _ (by positivity:0 < 2^(64*j.val))]
          rw [mul_comm];exact Nat.mul_mod_right _ _
        rw [h1,h2]
      have hstart1:iter1.iter.start.val=0:=by rw [hiter];exact hstart'
      have hend1:iter1.iter.end.val=j.val:=by rw [hiter]
      refine ⟨hstart1,by omega,?_,hk1V,?_,by omega⟩
      · -- main equation at e'-1=j
        have hiter_end:iter1.iter.end.val=j.val:=by rw [hiter]
        rw [hiter_end];have hNdecomp:q148 dividend/2^(64*j.val)=(q148 dividend/2^(64*e'))*2^64+wj:=by
          have h1:q148 dividend/2^(64*j.val)=2^64*(q148 dividend/2^(64*j.val)/2^64) +
              (q148 dividend/2^(64*j.val))%2^64:=(Nat.div_add_mod _ _).symm
          have h2:q148 dividend/2^(64*j.val)/2^64=q148 dividend/2^(64*e'):=by
            rw [Nat.div_div_eq_div_mul]
            congr 2
            have:e'=j.val+1:=by omega
            rw [this,q98]
          have h3:(q148 dividend/2^(64*j.val))%2^64=wj:=by
            rw [hwj_def,q41 dividend j.val hj4]
          have hcomm:2^64*(q148 dividend/2^(64*e'))=(q148 dividend/2^(64*e'))*2^64:=by ring
          rw [h1,h2,h3,hcomm]
        have hQdecomp:q148 quotient1/2^(64*j.val)=(q148 quo/2^(64*e'))*2^64+q.val:=by
          have hval1:q148 quotient1=q148 quo+q.val*2^(64*j.val):=by
            simp only [hword_qo,hi3,zero_mul,add_zero] at hup_val;omega
          have hQo:q148 quo=(q148 quo/2^(64*e'))*2^(64*e'):=by
            have h:=Nat.div_add_mod (q148 quo) (2^(64*e'));have hcomm:(q148 quo/2^(64*e'))*2^(64*e')=2^(64*e')*(q148 quo/2^(64*e')):=by ring
            omega
          have h4:2^(64*e')=2^(64*j.val)*2^64:=by
            have:e'=j.val+1:=by omega
            rw [this,q98]
          conv_lhs=>rw [hval1,hQo]
          nth_rewrite 2 [h4]
          have h5:(q148 quo/2^(64*e'))*(2^(64*j.val)*2^64) +
              q.val*2^(64*j.val)=((q148 quo/2^(64*e'))*2^64+q.val)*2^(64*j.val):=by ring
          rw [h5,Nat.mul_div_cancel _ (by positivity:0 < 2^(64*j.val))]
        rw [hNdecomp,hQdecomp];have hdm:d1.val=V*q.val+k1.val:=by
          have hle:V*q.val ≤ d1.val:=by
            rw [hq_val];exact Nat.mul_div_le _ _
          omega
        rw [hd1] at hdm
        clear_value V wj e'
        have hexp:((q148 dividend/2^(64*e')))*2^64+wj=((q148 quo/2^(64*e'))*2^64+q.val)*V+k1.val:=q45 (q148 dividend/2^(64*e'))
            (q148 quo/2^(64*e')) V wj k.val q.val k1.val heq hdm
        exact hexp
      · have hiter_end:iter1.iter.end.val=j.val:=by rw [hiter]
        rw [hiter_end];have hval1:q148 quotient1=q148 quo+q.val*2^(64*j.val):=by
          simp only [hword_qo,hi3,zero_mul,add_zero] at hup_val;omega
        rw [hval1];have hQo:q148 quo%2^(64*j.val)=0:=by
          apply Nat.mod_eq_zero_of_dvd
          have h1:2^(64*j.val) ∣ 2^(64*e'):=by
            apply pow_dvd_pow
            omega
          have h2:2^(64*e') ∣ q148 quo:=Nat.dvd_of_mod_eq_zero hQmod;exact dvd_trans h1 h2
        rw [add_comm,mul_comm q.val (2^(64*j.val)),add_comm (2^(64*j.val)*q.val) (q148 quo),Nat.add_mul_mod_self_left];exact hQo
    · rw [if_neg (show ¬it.iter.start.val < it.iter.end.val by omega)] at o_post
      obtain ⟨ho,hiter⟩:=o_post;subst ho;change (ok (ControlFlow.done (quo,k)))⦃_⦄;simp only [WP.spec_ok];have he'0:e'=0:=by omega
      refine ⟨?_,hkV⟩
      rw [he'0] at heq;have hpow:(2:ℕ)^(64*0)=1:=by norm_num
      rw [hpow,Nat.div_one,Nat.div_one] at heq;exact heq
  · show iter.iter.start.val=0∧iter.iter.end.val ≤ e∧q148 dividend/2^(64*iter.iter.end.val)=(q148 quotient/2^(64*iter.iter.end.val))*word divisor 0 +
          (0#u128).val∧(0#u128).val < word divisor 0∧q148 quotient%2^(64*iter.iter.end.val)=0
    refine ⟨hstart,by omega,?_,by simpa using hV,?_⟩
    · rw [hend,hQval]
      have hdiv:q148 dividend/2^(64*e)=0:=Nat.div_eq_of_lt hN;simp [hdiv]
    · rw [hend,hQval]
      simp
lemma q80 {α β:Type} {m:Result α} {p:α → Prop}
    {f:α → Result β} {r:β} (hm:m⦃p⦄) (h:(m >>= f)=ok r):∃a,p a∧f a=ok r:=by
  obtain ⟨a,ha,hpa⟩:=q61 hm;rw [ha] at h;simp only [Bind.bind,bind_ok] at h;exact ⟨a,hpa,h⟩
lemma q83 {a b:Usize} (ha:a.val ≤ 4) (hb:b.val ≤ 4):a.val+b.val ≤ Usize.max:=by
  cases System.Platform.numBits_eq with
  | inl hnb=>simp [Usize.max,Usize.numBits,hnb];omega
  | inr hnb=>simp [Usize.max,Usize.numBits,hnb];omega
theorem usize_add_spec' {a b:Usize} (h:a.val+b.val ≤ 4):(a+b)⦃c=>c.val=a.val+b.val⦄:=Usize.add_spec (q83 (by omega) (by omega))
theorem usize_sub_spec' {a b:Usize} (h:b.val ≤ a.val):(a-b)⦃c=>c.val=a.val-b.val⦄:=by
  obtain ⟨z,hz,hpost⟩:=q61 (Usize.sub_spec h);rw [hz];simp only [WP.spec_ok];exact hpost.1
theorem u128_div_spec' {a b:U128} (h:b.val ≠ 0):(a/b)⦃c=>c.val=a.val/b.val⦄:=U128.div_spec a h
theorem u128_mul_spec' {a b:U128} (h:a.val*b.val < 2^128):(a*b)⦃c=>c.val=a.val*b.val⦄:=U128.mul_spec (by
    have hmax:U128.max=2^128-1:=by simp [U128.max,U128.numBits]
    omega)
theorem u128_sub_spec' {a b:U128} (h:b.val ≤ a.val):(a-b)⦃c=>c.val=a.val-b.val⦄:=by
  obtain ⟨z,hz,hpost⟩:=q61 (U128.sub_spec h);rw [hz];simp only [WP.spec_ok];exact hpost.1
lemma q11 (w:U256) (carry:U64) (idx:ℕ) (hidx:idx < 4):word w idx=((carry.val*2^256+q148 w)/2^(64*idx))%2^64:=by
  have h0:word w 0 < 2^64:=q135 w 0 (by norm_num)
  have h1:word w 1 < 2^64:=q135 w 1 (by norm_num)
  have h2:word w 2 < 2^64:=q135 w 2 (by norm_num)
  have h3:word w 3 < 2^64:=q135 w 3 (by norm_num)
  rw [q125]
  interval_cases idx <;> omega
lemma q64 (E j t:ℕ):(E/2^(64*j))/2^(64*t)=E/2^(64*(j+t)):=by
  rw [Nat.div_div_eq_div_mul,q115]
lemma q15 {carry:U64} {w:U256} (h:carry.val*2^256+q148 w < 2^256):carry.val=0:=by
  by_contra hcon
  have h1:1 ≤ carry.val:=by omega
  have h2:2^256 ≤ carry.val*2^256:=Nat.le_mul_of_pos_left _ (by omega)
  omega
lemma q9 {w:U256} {m:ℕ} (hm:m ≤ 3) (hz:∀idx:ℕ,m < idx → idx < 4 → word w idx=0):q148 w < 2^(64*(m+1)):=by
  have h0:word w 0 < 2^64:=q135 w 0 (by norm_num)
  have h1:word w 1 < 2^64:=q135 w 1 (by norm_num)
  have h2:word w 2 < 2^64:=q135 w 2 (by norm_num)
  have h3:word w 3 < 2^64:=q135 w 3 (by norm_num)
  have hz1:m < 1 → word w 1=0:=fun h=>hz 1 h (by norm_num)
  have hz2:m < 2 → word w 2=0:=fun h=>hz 2 h (by norm_num)
  have hz3:m < 3 → word w 3=0:=fun h=>hz 3 h (by norm_num)
  rw [q125]
  interval_cases m <;> omega
lemma q13 {w:U256} {m idx:ℕ} (hval:q148 w < 2^(64*m)) (hm:m ≤ idx) (hidx:idx < 4):word w idx=0:=by
  rw [q41 w idx hidx];have hle:2^(64*m) ≤ 2^(64*idx):=Nat.pow_le_pow_right (by norm_num) (by omega)
  have:q148 w/2^(64*idx)=0:=Nat.div_eq_of_lt (by omega)
  simp [this]
lemma q111 {V H d0 vtop v2 u t q r:ℕ} (ht:2 ≤ t) (hV:V=vtop*2^(64*(t-1))+v2*2^(64*(t-2))+V%2^(64*(t-2))) (hH:H=d0*2^(64*(t-1))+u*2^(64*(t-2))+H%2^(64*(t-2))) (hd0:d0=vtop*q+r) (htest:q*v2 > r*2^64+u):H < q*V:=by
  set P:=2^(64*(t-2)) with hP_def
  set Vlow:=V%P with hVlow_def
  set Hlow:=H%P with hHlow_def
  have hP:0 < P:=by positivity
  have hB1:2^(64*(t-1))=P*2^64:=by
    have ht1:t-1=(t-2)+1:=by omega
    rw [ht1,q98]
  have hqV:q*V=q*vtop*(P*2^64)+q*v2*P+q*Vlow:=by
    conv_lhs=>rw [hV,hB1]
    ring
  have hHexp:H=q*vtop*(P*2^64)+r*2^64*P+u*P+Hlow:=by
    conv_lhs=>rw [hH,hd0,hB1]
    ring
  have hmul:(r*2^64+u+1)*P ≤ (q*v2)*P:=Nat.mul_le_mul_right P (by omega)
  have hmul2:(r*2^64+u+1)*P=r*2^64*P+u*P+P:=by ring
  have hlow:Hlow < P:=Nat.mod_lt _ hP;omega
lemma q90 {V H d0 vtop v2 u t q r:ℕ} (ht:2 ≤ t) (hV:V=vtop*2^(64*(t-1))+v2*2^(64*(t-2))+V%2^(64*(t-2))) (hH:H=d0*2^(64*(t-1))+u*2^(64*(t-2))+H%2^(64*(t-2))) (hd0:d0=vtop*q+r) (hcmp:q*v2 ≤ r*2^64+u) (hq:q ≤ 2^64) (hVge:2^(64*(t-1)) ≤ V):q*V ≤ H+V:=by
  set P:=2^(64*(t-2)) with hP_def
  set Vlow:=V%P with hVlow_def
  set Hlow:=H%P with hHlow_def
  have hP:0 < P:=by positivity
  have hB1:2^(64*(t-1))=P*2^64:=by
    have ht1:t-1=(t-2)+1:=by omega
    rw [ht1,q98]
  have hqV:q*V=q*vtop*(P*2^64)+q*v2*P+q*Vlow:=by
    conv_lhs=>rw [hV,hB1]
    ring
  have hHexp:H=q*vtop*(P*2^64)+r*2^64*P+u*P+Hlow:=by
    conv_lhs=>rw [hH,hd0,hB1]
    ring
  have hmul:(q*v2)*P ≤ (r*2^64+u)*P:=Nat.mul_le_mul_right P hcmp;have hmul2:(r*2^64+u)*P=r*2^64*P+u*P:=by ring
  have hqvlow:q*Vlow < V:=by
    calc q*Vlow ≤ 2^64*Vlow:=Nat.mul_le_mul_right _ hq
      _ < 2^64*P:=(Nat.mul_lt_mul_left (show 0 < 2^64 by norm_num)).mpr
            (Nat.mod_lt _ hP)
      _=2^(64*(t-1)):=by rw [hB1];ring
      _ ≤ V:=hVge
  omega
lemma q23 (w:U256) (idx:Usize) (hidx:idx.val=4):math.u256_math.U256Muldiv.get_word_u128 w idx=fail .arrayOutOfBounds:=by
  obtain ⟨a,b,c,d,hw⟩:=q149 w;unfold math.u256_math.U256Muldiv.get_word_u128 Array.index_usize;simp [hw,hidx]
lemma keyA {xP v1 qcVBj E carryP valdiv KP headP:ℕ} (hs:xP+KP=headP) (hm:v1+qcVBj=valdiv+KP) (hE:E=carryP+valdiv) (hh:headP=carryP):xP+v1+qcVBj=E+0:=by omega
lemma keyB {xP v1 qcVBj E carryP valdiv KP headP BP:ℕ} (hs:xP+KP=headP+BP) (hm:v1+qcVBj=valdiv+KP) (hE:E=carryP+valdiv) (hh:headP=carryP):xP+v1+qcVBj=E+BP:=by omega
lemma keyC {carryP val3 qcVBj E valdiv KP headP i9P v1:ℕ} (hs:i9P+KP=headP) (hu:val3+headP=v1+i9P) (hm:v1+qcVBj=valdiv+KP) (hE:E=carryP+valdiv):carryP+val3+qcVBj=E+0:=by omega
lemma keyD {carryP val3 qcVBj E valdiv KP headP i9P v1 BP:ℕ} (hs:i9P+KP=headP+BP) (hu:val3+headP=v1+i9P) (hm:v1+qcVBj=valdiv+KP) (hE:E=carryP+valdiv):carryP+val3+qcVBj=E+BP:=by omega
lemma q131 {xP v1 P BP:ℕ} (hs:xP+P ≤ BP) (hv:v1 < P):xP+v1 < BP:=by omega
lemma q126 {E P Q carryP val:ℕ} (hE:E < Q) (hle:Q ≤ P) (hdef:E=carryP+val):carryP+val < P:=by omega
lemma q65 {E2 qc V Bj E H low:ℕ} (hE2:E2+qc*V*Bj=E+0) (hE:E=H*Bj+low) (hlow:low < Bj) (hBj:0 < Bj) (hH:H < (qc+1)*V):E2 < V*Bj:=by
  have hHscaled:H*Bj < (qc+1)*V*Bj:=(Nat.mul_lt_mul_right hBj).mpr hH;have hfact:(qc+1)*V*Bj=qc*V*Bj+V*Bj:=by ring
  have hlt:E2 < V*Bj+low:=by omega
  have hmod:E2%Bj=low:=by
    have h1:(E2+qc*V*Bj)%Bj=low:=by
      rw [hE2,hE];simp [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hlow]
    have h2:(E2+qc*V*Bj)%Bj=E2%Bj:=by
      simp [Nat.add_mod,Nat.mul_mod_right]
    omega
  by_contra hcon
  push Not at hcon
  have hge:V*Bj+low ≤ E2:=by
    have hdecomp:E2=Bj*(E2/Bj)+low:=by
      have h:=Nat.div_add_mod E2 Bj;omega
    have hVle:V ≤ E2/Bj:=by
      by_contra hcon2
      push Not at hcon2
      have hmul:(E2/Bj+1)*Bj ≤ V*Bj:=Nat.mul_le_mul_right _ hcon2;have hfact2:(E2/Bj+1)*Bj=Bj*(E2/Bj)+Bj:=by ring
      omega
    have hmul:V*Bj ≤ Bj*(E2/Bj):=by
      have h:=Nat.mul_le_mul_right Bj hVle;have hcomm:Bj*(E2/Bj)=(E2/Bj)*Bj:=by ring
      omega
    omega
  omega
lemma q102 {E E2 E' qc V Bj Pjt B w c val2 val3 val5 carryP i13:ℕ} (hE2:E2+qc*V*Bj=E+B*Pjt) (hadd:val3+c*Pjt=val2+V*Bj) (hupd:val5+w*Pjt=val3+i13*Pjt) (hE2def:E2=carryP+val2) (hE'def:E'=carryP+val5) (hi13:i13=(w+c)%B) (hw:w < B) (hc:c ≤ 1) (hE'lt:E' < B*Pjt) (hEge:(qc-1)*V*Bj ≤ E) (hq:1 ≤ qc):E=E'+(qc-1)*V*Bj:=by
  have hqc:qc*V*Bj=(qc-1)*V*Bj+V*Bj:=by
    cases qc with
    | zero=>omega
    | succ n=>simp [Nat.succ_mul];ring
  have hscaled:i13*Pjt=w*Pjt+c*Pjt∨i13*Pjt+B*Pjt=w*Pjt+c*Pjt:=by
    by_cases hcase:w+c < B
    · left
      rw [hi13,Nat.mod_eq_of_lt hcase]
      ring
    · right
      have hmod:(w+c)%B=w+c-B:=by
        rw [Nat.mod_eq_sub_mod (by omega)]
        apply Nat.mod_eq_of_lt
        omega
      rw [hi13,hmod];have h1:(w+c-B)*Pjt+B*Pjt=(w+c)*Pjt:=by
        rw [← add_mul]
        congr 1
        omega
      rw [h1]
      ring
  rcases hscaled with hscaled | hscaled
  · omega
  · omega
lemma q133 {E2 qcVBj E BP:ℕ} (hE2:E2+qcVBj=E+BP) (hE2lt:E2 < BP):E < qcVBj:=by omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem q88 (index numd:Usize) (j t:ℕ) (hj:index.val=j) (ht:numd.val=t) (ht2:2 ≤ t) (ht4:t ≤ 4) (hjt:j+t ≤ 4) (dividend divisor quotient:U256) (carry:U64) (hVlo:2^(64*t)/2 ≤ q148 divisor) (hVhi:q148 divisor < 2^(64*t)) (hE:carry.val*2^256+q148 dividend < q148 divisor*2^(64*(j+1))) (hqword:word quotient j=0) (quotient' dividend':U256) (carry':U64) (h:math.u256_math.div_loop index numd dividend carry divisor quotient=ok ((quotient',dividend'),carry')):∃qf:ℕ,qf < 2^64∧carry.val*2^256+q148 dividend=(carry'.val*2^256+q148 dividend') +
          qf*q148 divisor*2^(64*j)∧carry'.val*2^256+q148 dividend' < q148 divisor*2^(64*j)∧q148 quotient'=q148 quotient+qf*2^(64*j):=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57
  set V:=q148 divisor with hV_def
  set E:=carry.val*2^256+q148 dividend with hE_def
  set H:=E/2^(64*j) with hH_def
  set vtop:=word divisor (t-1) with hvtop_def
  set v2:=word divisor (t-2) with hv2_def
  set head:=if j+t=4 then carry.val else word dividend (j+t) with hhead_def
  set d0v:=head*2^64+word dividend (j+t-1) with hd0v_def
  set u:=word dividend (j+t-2) with hu_def
  have hheadB:head < 2^64:=by
    rw [hhead_def]
    split
    · scalar_tac
    · exact q135 dividend (j+t) (by omega)
  have hvtopB:vtop < 2^64:=q135 divisor (t-1) (by omega)
  have hv2B:v2 < 2^64:=q135 divisor (t-2) (by omega)
  have huB:u < 2^64:=q135 dividend (j+t-2) (by omega)
  have hVpos:0 < V:=by
    have:0 < 2^(64*t)/2:=by
      apply Nat.div_pos _ (by norm_num)
      have h1:(2:ℕ)^(64*t) ≥ 2^128:=by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      omega
    omega
  unfold math.u256_math.div_loop at h;obtain ⟨i,hi,h⟩:=q80
    (usize_add_spec' (a:=index) (b:=numd) (by omega)) h
  rw [hj,ht] at hi;obtain ⟨div_hi,hdiv_hi,h⟩:∃div_hi:U64,div_hi.val=head∧(do
        let i1 ← i-1#usize
        let i2 ← math.u256_math.U256Muldiv.get_word dividend i1
        let d0 ← math.u256_math.hi_lo div_hi i2
        let i3 ← numd-1#usize
        let d1 ← math.u256_math.U256Muldiv.get_word_u128 divisor i3
        let qhat ← d0/d1
        let i4 ← d1*qhat
        let rhat ← d0-i4
        let i5 ← i-2#usize
        let d0_2 ← math.u256_math.U256Muldiv.get_word dividend i5
        let i6 ← numd-2#usize
        let d1_2 ← math.u256_math.U256Muldiv.get_word_u128 divisor i6
        let i7 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo rhat
        let cmp1 ← math.u256_math.hi_lo i7 d0_2
        let cmp2 ← lift (core.num.U128.wrapping_mul qhat d1_2)
        let qhat1 ← math.u256_math.div_loop_loop0 d1 qhat rhat d1_2 cmp1 cmp2
        let (dividend1,k) ← math.u256_math.div_loop_loop1
            ⟨0#usize,numd⟩ index dividend divisor
            qhat1 0#u128
        let d_head ← if i=math.u256_math.NUM_WORDS
          then ok (UScalar.cast .U128 carry)
          else
            do
            let i8 ← index+numd
            math.u256_math.U256Muldiv.get_word_u128 dividend1 i8
        let t_1 ← lift (core.num.U128.wrapping_sub d_head k)
        let (dividend2,dividend_carry_space1) ← if i=math.u256_math.NUM_WORDS
          then
            do
            let dividend_carry_space2 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
            ok (dividend1,dividend_carry_space2)
          else
            do
            let i8 ← index+numd
            let i9 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
            let dividend3 ← math.u256_math.U256Muldiv.update_word dividend1 i8 i9
            ok (dividend3,carry)
        if k > d_head
        then
          let qhat2 ← qhat1-1#u128
          let (dividend3,k1) ← math.u256_math.div_loop_loop2
              ⟨0#usize,numd⟩ index dividend2
              divisor 0#u128 t_1
          let i8 ← index+numd
          let i9 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
          let i10 ← lift (core.num.U128.wrapping_add i9 k1)
          let new_carry ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i10
          let (dividend4,dividend_carry_space2) ← if i=math.u256_math.NUM_WORDS
            then ok (dividend3,new_carry)
            else
              do
              let i11 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
              let i12 ← lift (core.num.U128.wrapping_add i11 k1)
              let i13 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i12
              let dividend5 ← math.u256_math.U256Muldiv.update_word dividend3 i8 i13
              ok (dividend5,dividend_carry_space1)
          let i11 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo qhat2
          let quotient1 ← math.u256_math.U256Muldiv.update_word quotient index i11
          ok ((quotient1,dividend4),dividend_carry_space2)
        else
          let i8 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo qhat1
          let quotient1 ← math.u256_math.U256Muldiv.update_word quotient index i8
          ok ((quotient1,dividend2),dividend_carry_space1))=ok ((quotient',dividend'),carry'):=by
    by_cases hjt4:j+t=4
    · have hi_eq:i=math.u256_math.NUM_WORDS:=by
        apply UScalar.eq_of_val_eq
        simp [hi,hjt4,math.u256_math.NUM_WORDS]
      rw [if_pos hi_eq] at h;obtain ⟨div_hi,hdiv_hi,h⟩:=q80
        (show (ok carry)⦃z=>z=carry⦄ by simp only [WP.spec_ok]) h
      refine ⟨div_hi,?_,h⟩
      rw [hdiv_hi,hhead_def,if_pos hjt4]
    · have hi_ne:¬i=math.u256_math.NUM_WORDS:=by
        intro hcon;have hival:i.val=4:=by
          rw [hcon];simp [math.u256_math.NUM_WORDS]
        omega
      rw [if_neg hi_ne] at h;obtain ⟨div_hi,hdiv_hi,h⟩:=q80
        (q67 dividend i (by omega)) h
      refine ⟨div_hi,?_,h⟩
      rw [hdiv_hi,hi,hhead_def,if_neg hjt4]
  have hpow_t:2^(64*t)=2^(64*(t-1))*2^64:=by
    have ht1:t=(t-1)+1:=by omega
    conv_lhs=>rw [ht1]
    rw [q98]
  have hpow_t1:2^(64*(t-1))=2^(64*(t-2))*2^64:=by
    have ht1:t-1=(t-2)+1:=by omega
    conv_lhs=>rw [ht1]
    rw [q98]
  have hVdecomp:V=vtop*2^(64*(t-1))+v2*2^(64*(t-2)) +
      V%2^(64*(t-2)):=by
    have h1:=q96 V (t-1);have ht1:(t-1)+1=t:=by omega
    rw [ht1] at h1;have hvtop_eq:vtop=(V/2^(64*(t-1)))%2^64:=by
      rw [hvtop_def,hV_def,q41 divisor (t-1) (by omega)]
    have h2:=q96 V (t-2);have ht2:(t-2)+1=t-1:=by omega
    rw [ht2] at h2;have hv2_eq:v2=(V/2^(64*(t-2)))%2^64:=by
      rw [hv2_def,hV_def,q41 divisor (t-2) (by omega)]
    have hVmod:V%2^(64*t)=V:=Nat.mod_eq_of_lt hVhi;rw [← hvtop_eq] at h1;rw [← hv2_eq] at h2;clear*- h1 h2 hVmod;omega
  have hVlow_lt:v2*2^(64*(t-2))+V%2^(64*(t-2)) < 2^(64*(t-1)):=by
    have h1:v2*2^(64*(t-2)) ≤ (2^64-1)*2^(64*(t-2)):=Nat.mul_le_mul_right _ (by omega)
    have h2:V%2^(64*(t-2)) < 2^(64*(t-2)):=Nat.mod_lt _ (by positivity)
    have h3:(2^64-1)*2^(64*(t-2))+2^(64*(t-2))=2^(64*(t-1)):=by
      rw [hpow_t1];ring
    omega
  have hvtop_ge:2^63 ≤ vtop:=by
    by_contra hcon
    push Not at hcon
    have h1:V < 2^63*2^(64*(t-1)):=by
      have hmul:vtop*2^(64*(t-1)) ≤ (2^63-1)*2^(64*(t-1)):=Nat.mul_le_mul_right _ (by omega)
      have hfact:(2^63-1)*2^(64*(t-1))+2^(64*(t-1))=2^63*2^(64*(t-1)):=by
        have hpos:0 < 2^(64*(t-1)):=by positivity
        omega
      omega
    have h2:2^63*2^(64*(t-1))=2^(64*t)/2:=by
      rw [hpow_t];have hpos:0 < 2^(64*(t-1)):=by positivity
      have hdiv:(2^(64*(t-1))*2^64)/2=2^(64*(t-1))*2^63:=by
        have hfact:2^(64*(t-1))*2^64=(2^(64*(t-1))*2^63)*2:=by ring
        rw [hfact,Nat.mul_div_cancel _ (by norm_num)]
      rw [hdiv]
      ring
    rw [h2] at h1;exact absurd h1 (not_lt.mpr hVlo)
  have hHlt:H < V*2^64:=by
    have hEdecomp:E=H*2^(64*j)+E%2^(64*j):=by
      have h:=Nat.div_add_mod E (2^(64*j));have hcomm:H*2^(64*j)=2^(64*j)*H:=by ring
      rw [hcomm];exact h.symm
    have hlow:E%2^(64*j) < 2^(64*j):=Nat.mod_lt _ (by positivity)
    have hpow_j:2^(64*(j+1))=2^(64*j)*2^64:=q98 j
    by_contra hcon
    push Not at hcon
    have hmul:V*2^64*2^(64*j) ≤ H*2^(64*j):=Nat.mul_le_mul_right _ hcon;have hmul2:V*2^(64*(j+1))=V*2^64*2^(64*j):=by
      rw [hpow_j];ring
    have hle:V*2^(64*(j+1)) ≤ E:=by
      rw [hmul2,hEdecomp];exact le_trans hmul (Nat.le_add_right _ _)
    clear*- hE hle;omega
  have hhead_eq:head=H/2^(64*t):=by
    have hdiv:H/2^(64*t)=E/2^(64*(j+t)):=by
      rw [hH_def,q64]
    by_cases hjt4:j+t=4
    · rw [hhead_def,if_pos hjt4,hdiv]
      have hjt64:64*(j+t)=256:=by omega
      rw [hjt64,hE_def];have hval:q148 dividend < 2^256:=q117 dividend;omega
    · rw [hhead_def,if_neg hjt4,hdiv]
      have hword:word dividend (j+t)=E/2^(64*(j+t))%2^64:=by
        rw [hE_def];exact q11 dividend carry (j+t) (by omega)
      rw [hword]
      apply Nat.mod_eq_of_lt
      have hElt:E < 2^(64*(j+t+1)):=by
        have h1:V*2^(64*(j+1)) < 2^(64*t)*2^(64*(j+1)):=(Nat.mul_lt_mul_right (show 0 < 2^(64*(j+1)) by positivity)).mpr hVhi
        have h2:2^(64*t)*2^(64*(j+1))=2^(64*(j+t+1)):=by
          rw [← q115]
          congr 2
          omega
        omega
      have hpow:2^(64*(j+t+1))=2^(64*(j+t))*2^64:=by
        have hji:j+t+1=(j+t)+1:=by ring
        rw [hji,q98]
      by_contra hcon
      push Not at hcon
      have hmul:2^64*2^(64*(j+t)) ≤ (E/2^(64*(j+t)))*2^(64*(j+t)):=Nat.mul_le_mul_right _ hcon;have hdecomp:E=(E/2^(64*(j+t)))*2^(64*(j+t)) +
          E%2^(64*(j+t)):=by
        have h:=Nat.div_add_mod E (2^(64*(j+t)));have hcomm:(E/2^(64*(j+t)))*2^(64*(j+t))=2^(64*(j+t))*(E/2^(64*(j+t))):=by ring
        rw [hcomm];exact h.symm
      omega
  have hd0v_eq:d0v=H/2^(64*(t-1)):=by
    have hword:word dividend (j+t-1)=(H/2^(64*(t-1)))%2^64:=by
      have h1:word dividend (j+t-1)=E/2^(64*(j+t-1))%2^64:=by
        rw [hE_def];exact q11 dividend carry (j+t-1) (by omega)
      have h2:H/2^(64*(t-1))=E/2^(64*(j+t-1)):=by
        rw [hH_def,q64]
        congr 2
        omega
      rw [h1,← h2]
    rw [hd0v_def,hhead_eq,hword];have hdiv:H/2^(64*(t-1))/2^64=H/2^(64*t):=by
      rw [Nat.div_div_eq_div_mul,← hpow_t]
    have hdecomp:H/2^(64*(t-1))=2^64*(H/2^(64*(t-1))/2^64) +
          (H/2^(64*(t-1)))%2^64:=(Nat.div_add_mod _ _).symm
    conv_rhs=>rw [hdecomp,hdiv]
    exact congrArg (·+(H/2^(64*(t-1)))%2^64) (mul_comm (H/2^(64*t)) (2^64))
  have hu_eq:u=(H/2^(64*(t-2)))%2^64:=by
    have h1:u=E/2^(64*(j+t-2))%2^64:=by
      rw [hu_def,hE_def];exact q11 dividend carry (j+t-2) (by omega)
    have h2:H/2^(64*(t-2))=E/2^(64*(j+t-2)):=by
      rw [hH_def,q64]
      congr 2
      omega
    rw [h1,← h2]
  have hHdecomp:H=d0v*2^(64*(t-1))+u*2^(64*(t-2)) +
      H%2^(64*(t-2)):=by
    have h2:=q96 H (t-2);have ht2:(t-2)+1=t-1:=by omega
    rw [ht2] at h2;rw [← hu_eq] at h2;have hdecomp:H=2^(64*(t-1))*(H/2^(64*(t-1))) +
        H%2^(64*(t-1)):=(Nat.div_add_mod _ _).symm
    rw [← hd0v_eq] at hdecomp
    conv_lhs=>rw [hdecomp,h2]
    clear*-
    ring
  have hd0v_lt:d0v < (vtop+1)*2^64:=by
    by_contra hcon
    push Not at hcon
    have hmul:(vtop+1)*2^64*2^(64*(t-1)) ≤ d0v*2^(64*(t-1)):=Nat.mul_le_mul_right _ hcon;have hVlt1:V < (vtop+1)*2^(64*(t-1)):=by
      have hmul2:vtop*2^(64*(t-1))+2^(64*(t-1))=(vtop+1)*2^(64*(t-1)):=by ring
      rw [hVdecomp]
      calc vtop*2^(64*(t-1))+v2*2^(64*(t-2))+V%2^(64*(t-2))=vtop*2^(64*(t-1)) +
              (v2*2^(64*(t-2))+V%2^(64*(t-2))):=by
            rw [add_assoc]
        _ < vtop*2^(64*(t-1))+2^(64*(t-1)):=Nat.add_lt_add_left hVlow_lt _
        _=(vtop+1)*2^(64*(t-1)):=by ring
    have hmul3:V*2^64 < (vtop+1)*2^64*2^(64*(t-1)):=by
      have h:=(Nat.mul_lt_mul_right (show 0 < 2^64 by norm_num)).mpr hVlt1
      have hcomm:(vtop+1)*2^(64*(t-1))*2^64=(vtop+1)*2^64*2^(64*(t-1)):=by ring
      clear*- h hcomm;omega
    have hHge:d0v*2^(64*(t-1)) ≤ H:=by
      rw [hHdecomp,add_assoc];exact Nat.le_add_right _ _
    clear*- hHlt hHge hmul hmul3;omega
  obtain ⟨i1,hi1,h⟩:=q80
    (usize_sub_spec' (a:=i) (b:=1#usize) (by show (1:ℕ) ≤ i.val;omega)) h
  have hi1v:i1.val=j+t-1:=by
    have h1v:(1#usize).val=1:=rfl;omega
  obtain ⟨i2,hi2,h⟩:=q80
    (q67 dividend i1 (by omega)) h
  rw [hi1v] at hi2;obtain ⟨d0,hd0,h⟩:=q80 (q112 div_hi i2) h;rw [hdiv_hi,hi2] at hd0;have hd0v:d0.val=d0v:=hd0;obtain ⟨i3,hi3,h⟩:=q80
    (usize_sub_spec' (a:=numd) (b:=1#usize) (by show (1:ℕ) ≤ numd.val;omega)) h
  have hi3v:i3.val=t-1:=by
    have h1v:(1#usize).val=1:=rfl;omega
  obtain ⟨d1,hd1,h⟩:=q80
    (q22 divisor i3 (by omega)) h
  rw [hi3v] at hd1;have hd1v:d1.val=vtop:=hd1;obtain ⟨qhat,hqhat,h⟩:=q80
    (u128_div_spec' (a:=d0) (b:=d1) (by rw [hd1v];omega)) h
  rw [hd0v,hd1v] at hqhat;have hprod_le:vtop*qhat.val ≤ d0v:=by
    rw [hqhat];exact Nat.mul_div_le d0v vtop
  have hprod_lt:d1.val*qhat.val < 2^128:=by
    rw [hd1v];have h1:(vtop+1)*2^64 ≤ 2^64*2^64:=Nat.mul_le_mul_right _ (by omega)
    have h2:(2:ℕ)^64*2^64=2^128:=by ring
    exact lt_of_le_of_lt hprod_le
      (lt_of_lt_of_le hd0v_lt (h2 ▸ h1))
  obtain ⟨i4,hi4,h⟩:=q80 (u128_mul_spec' hprod_lt) h;rw [hd1v] at hi4;obtain ⟨rhat,hrhat,h⟩:=q80
    (u128_sub_spec' (a:=d0) (b:=i4) (by rw [hd0v,hi4];exact hprod_le)) h
  rw [hd0v,hi4] at hrhat;have hd0eq:d0v=vtop*qhat.val+rhat.val:=by
    clear*- hrhat hprod_le;omega
  have hrhat_lt:rhat.val < vtop:=by
    have hmod:d0v%vtop < vtop:=Nat.mod_lt _ (by omega)
    have hdecomp:=Nat.div_add_mod d0v vtop;rw [hqhat] at hrhat
    clear_value vtop d0v
    clear*- hrhat hmod hdecomp;omega
  obtain ⟨i5,hi5,h⟩:=q80
    (usize_sub_spec' (a:=i) (b:=2#usize) (by show (2:ℕ) ≤ i.val;omega)) h
  have hi5v:i5.val=j+t-2:=by
    have h2v:(2#usize).val=2:=rfl;omega
  obtain ⟨d0_2,hd02,h⟩:=q80
    (q67 dividend i5 (by omega)) h
  rw [hi5v] at hd02;have hd02v:d0_2.val=u:=hd02;obtain ⟨i6,hi6,h⟩:=q80
    (usize_sub_spec' (a:=numd) (b:=2#usize) (by show (2:ℕ) ≤ numd.val;omega)) h
  have hi6v:i6.val=t-2:=by
    have h2v:(2#usize).val=2:=rfl;omega
  obtain ⟨d1_2,hd12,h⟩:=q80
    (q22 divisor i6 (by omega)) h
  rw [hi6v] at hd12;have hd12v:d1_2.val=v2:=hd12;obtain ⟨i7,hi7,h⟩:=q80 (q144 rhat) h;have hi7v:i7.val=rhat.val:=by
    rw [hi7,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨cmp1,hcmp1,h⟩:=q80 (q112 i7 d0_2) h;rw [hi7v,hd02v] at hcmp1;obtain ⟨cmp2,hcmp2,h⟩:=q80
    (show (lift (core.num.U128.wrapping_mul qhat d1_2))⦃z=>z.val=(qhat.val*v2)%2^128⦄ by
      simp only [lift,WP.spec_ok];simp [core.num.U128.wrapping_mul,hd12v,U128.size,U128.numBits]) h
  have hqhat_le:qhat.val ≤ 2^64+1:=by
    have hlt:d0v < vtop*(2^64+2):=by
      have h1:(vtop+1)*2^64 ≤ vtop*(2^64+2):=by
        have h2:2^64 ≤ 2*vtop:=by omega
        have hfact1:(vtop+1)*2^64=vtop*2^64+2^64:=by ring
        have hfact2:vtop*(2^64+2)=vtop*2^64+2*vtop:=by ring
        clear*- h2 hfact1 hfact2;omega
      exact lt_of_lt_of_le hd0v_lt h1
    have hdiv:d0v/vtop < 2^64+2:=Nat.div_lt_of_lt_mul hlt;rw [hqhat];exact Nat.le_of_lt_succ hdiv
  have hHq:H < (qhat.val+1)*V:=by
    have hlow:u*2^(64*(t-2))+H%2^(64*(t-2)) < 2^(64*(t-1)):=by
      have h1:u*2^(64*(t-2)) ≤ (2^64-1)*2^(64*(t-2)):=Nat.mul_le_mul_right _ (by omega)
      have h2:H%2^(64*(t-2)) < 2^(64*(t-2)):=Nat.mod_lt _ (by positivity)
      have h3:(2^64-1)*2^(64*(t-2))+2^(64*(t-2))=2^(64*(t-1)):=by
        rw [hpow_t1];ring
      clear*- h1 h2 h3;omega
    have hH1:H < (d0v+1)*2^(64*(t-1)):=by
      have hfact:(d0v+1)*2^(64*(t-1))=d0v*2^(64*(t-1))+2^(64*(t-1)):=by ring
      clear*- hHdecomp hlow hfact;omega
    have hle1:(d0v+1)*2^(64*(t-1)) ≤ (qhat.val+1)*vtop*2^(64*(t-1)):=by
      apply Nat.mul_le_mul_right
      have hfact:(qhat.val+1)*vtop=vtop*qhat.val+vtop:=by ring
      clear*- hd0eq hrhat_lt hfact;omega
    have hle2:(qhat.val+1)*vtop*2^(64*(t-1)) ≤ (qhat.val+1)*V:=by
      have hvtop_le:vtop*2^(64*(t-1)) ≤ V:=by omega
      have h:=Nat.mul_le_mul_left (qhat.val+1) hvtop_le;have hcomm:(qhat.val+1)*(vtop*2^(64*(t-1)))=(qhat.val+1)*vtop*2^(64*(t-1)):=by ring
      omega
    omega
  obtain ⟨qhat1,hqhat1,h⟩:=q80
    (q16 d1 qhat rhat d1_2 cmp1 cmp2 H V d0v vtop v2 u hd1v hd12v hvtop_ge hvtopB hv2B huB hqhat_le hd0eq hrhat_lt hcmp1 hcmp2 hHq (by omega) hVpos (fun q r hd hgt=>q111 ht2 hVdecomp hHdecomp hd hgt)) h
  obtain ⟨hq1_le,hHq1,r,hd0eq1,hr_lt,hdisj⟩:=hqhat1;have hq1_lt:qhat1.val < 2^64:=by
    by_contra hcon
    push Not at hcon
    have hq1_eq:qhat1.val=2^64:=by omega
    rcases hdisj with ⟨h1,-⟩ | hr_ge
    · omega
    · have hfact:(vtop+1)*2^64=vtop*2^64+2^64:=by ring
      rw [hq1_eq] at hd0eq1
      clear_value vtop d0v
      clear*- hd0eq1 hr_ge hd0v_lt hfact;omega
  have hcmp_q1:qhat1.val*v2 ≤ r*2^64+u:=by
    rcases hdisj with ⟨-,h1⟩ | hr_ge
    · exact h1
    · have h1:qhat1.val*v2 ≤ 2^64*(2^64-1):=Nat.mul_le_mul hq1_le (by omega)
      have h2:(2^64:ℕ)*(2^64-1) ≤ r*2^64+u:=by
        have h3:r*2^64 ≥ 2^64*2^64:=Nat.mul_le_mul_right _ hr_ge;omega
      omega
  have hVge:2^(64*(t-1)) ≤ V:=by
    have h1:2^63*2^(64*(t-1)) ≤ vtop*2^(64*(t-1)):=Nat.mul_le_mul_right _ hvtop_ge;omega
  have hqV_le:qhat1.val*V ≤ H+V:=q90 ht2 hVdecomp hHdecomp hd0eq1 hcmp_q1 hq1_le hVge;obtain ⟨⟨dividend1,k⟩,hmulsub,h⟩:=q80
    (q18 index j t hj dividend divisor qhat1 hq1_lt hjt ⟨0#usize,numd⟩ (by simp) (by simp [ht])) h
  obtain ⟨K,hK_le,hK_lt,hmulsub_eq,hk_eq,hmulsub_words⟩:=hmulsub;have hVmod_t:q148 divisor%2^(64*t)=V:=Nat.mod_eq_of_lt hVhi;rw [hVmod_t] at hmulsub_eq;have hElt:E < 2^(64*(j+t+1)):=by
    have h1:V*2^(64*(j+1)) < 2^(64*t)*2^(64*(j+1)):=(Nat.mul_lt_mul_right (show 0 < 2^(64*(j+1)) by positivity)).mpr hVhi
    have h2:2^(64*t)*2^(64*(j+1))=2^(64*(j+t+1)):=by
      rw [← q115]
      congr 2
      omega
    clear*- hE h1 h2;omega
  have hEdecomp_j:E=H*2^(64*j)+E%2^(64*j):=by
    have h:=Nat.div_add_mod E (2^(64*j));have hcomm:H*2^(64*j)=2^(64*j)*H:=by ring
    rw [hcomm];exact h.symm
  have hElow:E%2^(64*j) < 2^(64*j):=Nat.mod_lt _ (by positivity)
  have hdhead_spec:(if i=math.u256_math.NUM_WORDS then ok (UScalar.cast .U128 carry) else do
         let i8 ← index+numd
         math.u256_math.U256Muldiv.get_word_u128 dividend1 i8)
       ⦃z=>z.val=head⦄:=by
    by_cases hjt4:j+t=4
    · have hi_eq:i=math.u256_math.NUM_WORDS:=by
        apply UScalar.eq_of_val_eq
        simp [hi,hjt4,math.u256_math.NUM_WORDS]
      rw [if_pos hi_eq];simp only [WP.spec_ok];have hcast:(UScalar.cast .U128 carry).val=carry.val:=U64.cast_U128_val_eq carry;rw [hcast,hhead_def,if_pos hjt4]
    · have hi_ne:¬i=math.u256_math.NUM_WORDS:=by
        intro hcon;have hival:i.val=4:=by
          rw [hcon];simp [math.u256_math.NUM_WORDS]
        omega
      rw [if_neg hi_ne]
      refine Aeneas.Std.WP.spec_bind
        (usize_add_spec' (a:=index) (b:=numd) (by omega)) ?_
      intro i8 hi8;rw [hj,ht] at hi8
      step*
  obtain ⟨d_head,hd_head,h⟩:=q80 hdhead_spec h;obtain ⟨t_1,ht1,h⟩:=q80
    (show (lift (core.num.U128.wrapping_sub d_head k))⦃z=>z.val%2^64=(head+2^64-K)%2^64⦄ by
      simp only [lift,WP.spec_ok,core.num.U128.wrapping_sub_val_eq,hd_head,hk_eq,UScalar.size,show UScalarTy.U128.numBits=128 from rfl];clear*- hheadB hK_lt;omega) h
  have hdiv2_spec:(if i=math.u256_math.NUM_WORDS then do
         let dividend_carry_space2 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
         ok (dividend1,dividend_carry_space2)
       else do
         let i8 ← index+numd
         let i9 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo t_1
         let dividend3 ← math.u256_math.U256Muldiv.update_word dividend1 i8 i9
         ok (dividend3,carry))
       ⦃p=>(p.2.val*2^256+q148 p.1)+qhat1.val*V*2^(64*j)=E+(if K ≤ head then 0 else 2^64*2^(64*(j+t)))∧p.2.val*2^256+q148 p.1 < 2^(64*(j+t+1))∧(j+t < 4 → word p.1 (j+t)=(head+2^64-K)%2^64∧p.2=carry)∧(j+t=4 → p.1=dividend1)⦄:=by
    by_cases hjt4:j+t=4
    · have hi_eq:i=math.u256_math.NUM_WORDS:=by
        apply UScalar.eq_of_val_eq
        simp [hi,hjt4,math.u256_math.NUM_WORDS]
      rw [if_pos hi_eq]
      refine Aeneas.Std.WP.spec_bind (q144 t_1) ?_
      intro x hx;simp only [WP.spec_ok];have hxval:x.val=(head+2^64-K)%2^64:=by rw [hx,ht1]
      have hhead_carry:head=carry.val:=by
        rw [hhead_def,if_pos hjt4]
      have hP:2^(64*(j+t))=2^256:=by rw [hjt4]
      show (x.val*2^256+q148 dividend1)+qhat1.val*V*2^(64*j)=E+(if K ≤ head then 0 else 2^64*2^(64*(j+t)))∧x.val*2^256+q148 dividend1 < 2^(64*(j+t+1))∧(j+t < 4 → word dividend1 (j+t)=(head+2^64-K)%2^64∧x=carry)∧(j+t=4 → True)
      refine ⟨?_,?_,fun hlt=>absurd hjt4 (Nat.ne_of_lt hlt),fun _=>trivial⟩
      · by_cases hK:K ≤ head
        · rw [if_pos hK]
          have hx2:x.val=head-K:=by
            have hrewrite:head+2^64-K=(head-K)+2^64:=by omega
            rw [hxval,hrewrite,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          have hscaled:x.val*2^256+K*2^256=head*2^256:=by
            rw [hx2,← add_mul]
            congr 1
            omega
          rw [hP] at hmulsub_eq;exact keyA hscaled hmulsub_eq hE_def (by rw [hhead_carry])
        · rw [if_neg hK,hP]
          have hx2:x.val=head+2^64-K:=by
            rw [hxval,Nat.mod_eq_of_lt (by omega)]
          have hscaled:x.val*2^256+K*2^256=head*2^256+2^64*2^256:=by
            rw [hx2];have h1:(head+2^64-K)*2^256+K*2^256=(head+2^64)*2^256:=by
              rw [← add_mul]
              congr 1
              omega
            rw [h1]
            ring
          rw [hP] at hmulsub_eq;exact keyB hscaled hmulsub_eq hE_def (by rw [hhead_carry])
      · have hxlt:x.val < 2^64:=by omega
        have hval1:q148 dividend1 < 2^256:=q117 dividend1;have hpow:2^(64*(j+t+1))=2^64*2^256:=by
          have hexp:64*(j+t+1)=64+256:=by omega
          rw [hexp,pow_add]
        rw [hpow];have hscaled:x.val*2^256+2^256 ≤ 2^64*2^256:=by
          have h1:(x.val+1)*2^256 ≤ 2^64*2^256:=Nat.mul_le_mul_right _ (by omega)
          have hfact:(x.val+1)*2^256=x.val*2^256+2^256:=by ring
          omega
        exact q131 hscaled hval1
    · have hi_ne:¬i=math.u256_math.NUM_WORDS:=by
        intro hcon;have hival:i.val=4:=by
          rw [hcon];simp [math.u256_math.NUM_WORDS]
        omega
      rw [if_neg hi_ne]
      refine Aeneas.Std.WP.spec_bind
        (usize_add_spec' (a:=index) (b:=numd) (by omega)) ?_
      intro i8 hi8;rw [hj,ht] at hi8
      refine Aeneas.Std.WP.spec_bind (q144 t_1) ?_
      intro i9 hi9;have hi9val:i9.val=(head+2^64-K)%2^64:=by rw [hi9,ht1]
      refine Aeneas.Std.WP.spec_bind
        (q32 dividend1 i8 i9 (by omega)) ?_
      intro dividend3 hupd;simp only [WP.spec_ok];obtain ⟨hupd_eq,hupd_words,hupd_word⟩:=hupd;rw [hi8] at hupd_eq hupd_words hupd_word;have hword1_head:word dividend1 (j+t)=head:=by
        rw [hmulsub_words (j+t) (by omega) (Or.inr (le_refl _)),hhead_def,if_neg hjt4]
      rw [hword1_head] at hupd_eq;have hcarry0:carry.val=0:=by
        apply q15
        have hle:2^(64*(j+t+1)) ≤ 2^256:=by
          have h1:(2:ℕ)^(64*(j+t+1)) ≤ 2^(64*4):=Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at h1 ⊢
          exact h1
        exact q126 hElt hle hE_def
      show (carry.val*2^256+q148 dividend3) +
          qhat1.val*V*2^(64*j)=E+(if K ≤ head then 0 else 2^64*2^(64*(j+t)))∧carry.val*2^256+q148 dividend3 < 2^(64*(j+t+1))∧(j+t < 4 → word dividend3 (j+t)=(head+2^64-K)%2^64∧True)∧(j+t=4 → dividend3=dividend1)
      refine ⟨?_,?_,fun _=>⟨?_,trivial⟩,fun h4=>absurd h4 hjt4⟩
      · by_cases hK:K ≤ head
        · rw [if_pos hK]
          have hi92:i9.val=head-K:=by
            have hrewrite:head+2^64-K=(head-K)+2^64:=by omega
            rw [hi9val,hrewrite,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
          have hscaled:i9.val*2^(64*(j+t))+K*2^(64*(j+t))=head*2^(64*(j+t)):=by
            rw [hi92,← add_mul]
            congr 1
            omega
          exact keyC hscaled hupd_eq hmulsub_eq hE_def
        · rw [if_neg hK]
          have hi92:i9.val=head+2^64-K:=by
            rw [hi9val,Nat.mod_eq_of_lt (by omega)]
          have hscaled:i9.val*2^(64*(j+t))+K*2^(64*(j+t))=head*2^(64*(j+t))+2^64*2^(64*(j+t)):=by
            rw [hi92];have h1:(head+2^64-K)*2^(64*(j+t)) +
                K*2^(64*(j+t))=(head+2^64)*2^(64*(j+t)):=by
              rw [← add_mul]
              congr 1
              omega
            rw [h1]
            ring
          exact keyD hscaled hupd_eq hmulsub_eq hE_def
      · have hval3:q148 dividend3 < 2^(64*(j+t+1)):=by
          apply q9 (m:=j+t) (by omega)
          intro idx hidx_gt hidx_lt;rw [hupd_words idx hidx_lt (by omega),hmulsub_words idx hidx_lt (Or.inr (by omega))]
          apply q13 (m:=j+t+1) _ (by omega) hidx_lt
          have hvaldiv:q148 dividend=E:=by
            rw [hE_def,hcarry0];simp
          rw [hvaldiv];exact hElt
        rw [hcarry0];simp;exact hval3
      · rw [hupd_word,hi9val]
  obtain ⟨⟨dividend2,carry1⟩,hdiv2,h⟩:=q80 hdiv2_spec h;obtain ⟨hE2eq,hE2lt,hE2word,hE2eq4⟩:=hdiv2
  set E2:=carry1.val*2^256+q148 dividend2 with hE2_def
  have hcond:(k > d_head) ↔ K > head:=by
    simp [hk_eq,hd_head]
  by_cases hKhead:K > head
  · simp only [hcond.mpr hKhead,↓reduceIte] at h
    rw [if_neg (by omega:¬K ≤ head)] at hE2eq
    have hqc_pos:1 ≤ qhat1.val:=by omega
    obtain ⟨qhat2,hqhat2,h⟩:=q80
      (u128_sub_spec' (a:=qhat1) (b:=1#u128) (by show (1:ℕ) ≤ qhat1.val;omega)) h
    have hqhat2val:qhat2.val=qhat1.val-1:=by
      have h1v:(1#u128).val=1:=rfl;omega
    obtain ⟨⟨dividend3,k1⟩,haddback,h⟩:=q80
      (q14 index j t hj dividend2 divisor t_1 hjt ⟨0#usize,numd⟩ (by simp) (by simp [ht])) h
    obtain ⟨c,hc_le,hadd_eq,hk1_eq,hadd_words⟩:=haddback;rw [hVmod_t] at hadd_eq;obtain ⟨i8,hi8,h⟩:=q80
      (usize_add_spec' (a:=index) (b:=numd) (by omega)) h
    rw [hj,ht] at hi8;have hjt_lt:j+t < 4:=by
      by_contra hcon
      have hjt4:j+t=4:=by omega
      rw [q23 dividend3 i8 (by omega)] at h
      simp at h
    obtain ⟨i9,hi9,h⟩:=q80
      (q22 dividend3 i8 (by omega)) h
    rw [hi8] at hi9;have hword3_head:word dividend3 (j+t)=head+2^64-K:=by
      rw [hadd_words (j+t) (by omega) (Or.inr (le_refl _)),(hE2word hjt_lt).1,Nat.mod_eq_of_lt (by omega)]
    rw [hword3_head] at hi9;obtain ⟨i10,hi10,h⟩:=q80
      (show (lift (core.num.U128.wrapping_add i9 k1))⦃z=>z.val%2^64=(head+2^64-K+c)%2^64⦄ by
        simp only [lift,WP.spec_ok,core.num.U128.wrapping_add_val_eq,hi9,hk1_eq,UScalar.size,show UScalarTy.U128.numBits=128 from rfl];clear*- hheadB hK_lt hc_le;omega) h
    obtain ⟨new_carry,hnew_carry,hrest⟩:=q80 (q144 i10) h;have hi_ne:¬i=math.u256_math.NUM_WORDS:=by
      intro hcon;have hival:i.val=4:=by
        rw [hcon];simp [math.u256_math.NUM_WORDS]
      omega
    simp only [hi_ne,↓reduceIte] at hrest;have hinner_spec:(do
          let i11 ← math.u256_math.U256Muldiv.get_word_u128 dividend3 i8
          let i12 ← lift (core.num.U128.wrapping_add i11 k1)
          let i13 ← U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo i12
          let dividend5 ← math.u256_math.U256Muldiv.update_word dividend3 i8 i13
          ok (dividend5,carry1))
         ⦃p=>∃dividend5:U256,p=(dividend5,carry1)∧q148 dividend5+(head+2^64-K)*2^(64*(j+t))=q148 dividend3 +
                ((head+2^64-K+c)%2^64)*2^(64*(j+t))∧∀idx:ℕ,idx < 4 → idx ≠ j+t → word dividend5 idx=word dividend3 idx⦄:=by
      refine Aeneas.Std.WP.spec_bind
        (q22 dividend3 i8 (by omega)) ?_
      intro i11 hi11;rw [hi8,hword3_head] at hi11
      refine Aeneas.Std.WP.spec_bind
        (show (lift (core.num.U128.wrapping_add i11 k1))⦃z=>z.val%2^64=(head+2^64-K+c)%2^64⦄ by
          simp only [lift,WP.spec_ok,core.num.U128.wrapping_add_val_eq,hi11,hk1_eq,UScalar.size,show UScalarTy.U128.numBits=128 from rfl];clear*- hheadB hK_lt hc_le;omega) ?_
      intro i12 hi12
      refine Aeneas.Std.WP.spec_bind (q144 i12) ?_
      intro i13 hi13;have hi13val:i13.val=(head+2^64-K+c)%2^64:=by
        rw [hi13,hi12]
      refine Aeneas.Std.WP.spec_bind
        (q32 dividend3 i8 i13 (by omega)) ?_
      intro dividend5 hupd;obtain ⟨hupd_eq,hupd_words,hupd_word⟩:=hupd;rw [hi8,hword3_head,hi13val] at hupd_eq;rw [hi8] at hupd_words;simp only [WP.spec_ok];exact ⟨dividend5,rfl,hupd_eq,hupd_words⟩
    obtain ⟨⟨dividend4x,carry2x⟩,hinner_eq,hinner⟩:=q61 hinner_spec;rw [hinner_eq] at hrest;simp only [Bind.bind,bind_ok] at hrest;obtain ⟨dividend5,hpair,hupd_eq,hupd_words⟩:=hinner;simp only [Prod.mk.injEq] at hpair;obtain ⟨rfl,rfl⟩:=hpair;obtain ⟨i14,hi14,h⟩:=q80 (q144 qhat2) hrest;have hi14val:i14.val=qhat1.val-1:=by
      rw [hi14,hqhat2val,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨quotient1,hquot1,h⟩:=q80
      (q32 quotient index i14 (by omega)) h
    obtain ⟨hquot1_eq,-,-⟩:=hquot1;rw [hj,hi14val,hqword] at hquot1_eq;simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨⟨hquot',hdiv'⟩,hcarry'⟩:=h;have hcarry2x_eq:carry2x=carry:=(hE2word hjt_lt).2;have hcarry0:carry.val=0:=by
      apply q15
      have hle:2^(64*(j+t+1)) ≤ 2^256:=by
        have h1:(2:ℕ)^(64*(j+t+1)) ≤ 2^(64*4):=Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1 ⊢
        exact h1
      exact q126 hElt hle hE_def
    have hE'lt:carry2x.val*2^256+q148 dividend4x < 2^64*2^(64*(j+t)):=by
      have hval5:q148 dividend4x < 2^(64*(j+t+1)):=by
        apply q9 (m:=j+t) (by omega)
        intro idx hidx_gt hidx_lt;rw [hupd_words idx hidx_lt (by omega),hadd_words idx hidx_lt (Or.inr (by omega))]
        apply q13 (m:=j+t+1) _ (by omega) hidx_lt
        omega
      have hpow:2^(64*(j+t+1))=2^64*2^(64*(j+t)):=by
        have hji:j+t+1=(j+t)+1:=by ring
        rw [hji,q98]
        ring
      rw [hcarry2x_eq,hcarry0];simp;omega
    have hEge:(qhat1.val-1)*V*2^(64*j) ≤ E:=by
      have hle1:(qhat1.val-1)*V ≤ H:=by
        have hfact:qhat1.val*V=(qhat1.val-1)*V+V:=by
          cases hqc:qhat1.val with
          | zero=>omega
          | succ n=>simp [Nat.succ_mul]
        omega
      have hle2:(qhat1.val-1)*V*2^(64*j) ≤ H*2^(64*j):=Nat.mul_le_mul_right _ hle1;omega
    have hEq:E=(carry2x.val*2^256+q148 dividend4x) +
        (qhat1.val-1)*V*2^(64*j):=q102 hE2eq hadd_eq hupd_eq rfl rfl rfl
        (by clear*- hKhead hheadB;omega) hc_le
        hE'lt hEge hqc_pos
    refine ⟨qhat1.val-1,by omega,?_,?_,?_⟩
    · rw [← hdiv',← hcarry']
      exact hEq
    · rw [← hdiv',← hcarry']
      have hE2eq':(carry2x.val*2^256+q148 dividend4x) +
          (qhat1.val-1)*V*2^(64*j)=E+0:=by
        rw [hEq];simp
      have hH':H < (qhat1.val-1+1)*V:=by
        have hsucc:qhat1.val-1+1=qhat1.val:=by omega
        rw [hsucc];have hEltqc:E < qhat1.val*V*2^(64*j):=by
          have hpow:2^(64*(j+t+1))=2^64*2^(64*(j+t)):=by
            have hji:j+t+1=(j+t)+1:=by ring
            rw [hji,q98]
            ring
          exact q133 hE2eq (hpow ▸ hE2lt)
        have hdiv:E/2^(64*j) < qhat1.val*V:=(Nat.div_lt_iff_lt_mul (by positivity)).mpr hEltqc
        exact hdiv
      exact q65 hE2eq' hEdecomp_j hElow (by positivity) hH'
    · rw [← hquot']
      clear*- hquot1_eq;omega
  · simp only [show ¬(k > d_head) from fun hcon=>hKhead (hcond.mp hcon),↓reduceIte] at h
    have hKle:K ≤ head:=by omega
    rw [if_pos hKle] at hE2eq;obtain ⟨i8,hi8,h⟩:=q80 (q144 qhat1) h;have hi8val:i8.val=qhat1.val:=by
      rw [hi8,Nat.mod_eq_of_lt hq1_lt]
    obtain ⟨quotient1,hquot1,h⟩:=q80
      (q32 quotient index i8 (by omega)) h
    obtain ⟨hquot1_eq,-,-⟩:=hquot1;rw [hj,hi8val,hqword] at hquot1_eq;simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨⟨hquot',hdiv'⟩,hcarry'⟩:=h
    refine ⟨qhat1.val,hq1_lt,?_,?_,?_⟩
    · rw [← hdiv',← hcarry',← hE2_def,hE2eq]
      simp
    · rw [← hdiv',← hcarry',← hE2_def]
      have hHscaled:H*2^(64*j) < (qhat1.val+1)*V*2^(64*j):=(Nat.mul_lt_mul_right (show 0 < 2^(64*j) by positivity)).mpr hHq1
      have hfact:(qhat1.val+1)*V*2^(64*j)=qhat1.val*V*2^(64*j)+V*2^(64*j):=by ring
      exact q65 hE2eq hEdecomp_j hElow (by positivity) hHq1
    · rw [← hquot']
      clear*- hquot1_eq;omega
lemma q89 {α β:Type} {m:Result α} {f:α → Result β} {r:β} (h:(m >>= f)=ok r):∃a,m=ok a∧f a=ok r:=by
  cases m with
  | ret a =>
    refine ⟨a,rfl,?_⟩
    simpa [Bind.bind,bind_ok] using h
  | vis e =>
    simp [Bind.bind] at h
  | div =>
    simp [Bind.bind] at h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem q85 (e t:ℕ) (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val=e) (het:e+t ≤ 5) (ht2:2 ≤ t) (ht4:t ≤ 4) (divisor dividend quotient:U256) (numd:Usize) (ht:numd.val=t) (carry:U64) (hVlo:2^(64*t)/2 ≤ q148 divisor) (hVhi:q148 divisor < 2^(64*t)) (hE:carry.val*2^256+q148 dividend < q148 divisor*2^(64*e)) (hQwords:∀idx:ℕ,idx < e → word quotient idx=0) (dividend' quotient':U256) (h:math.u256_math.U256Muldiv.div_loop1 iter divisor dividend quotient numd carry=ok (dividend',quotient')):∃carry':U64,carry'.val*2^256+q148 dividend' < q148 divisor∧carry.val*2^256+q148 dividend=(carry'.val*2^256+q148 dividend')+(q148 quotient'-q148 quotient)*q148 divisor∧q148 quotient ≤ q148 quotient':=by
  induction e generalizing iter dividend quotient carry with
  | zero =>
    unfold math.u256_math.U256Muldiv.div_loop1 at h;unfold loop at h;obtain ⟨r,hr,h⟩:=q89 h;unfold math.u256_math.U256Muldiv.div_loop1.body at hr;obtain ⟨⟨o,iter1⟩,ho,hr⟩:=q80 (q17 iter) hr;rw [if_neg (by omega)] at ho
    obtain ⟨ho_none,-⟩:=ho;change o=none at ho_none;rw [ho_none] at hr;change ok (ControlFlow.done (dividend,quotient))=ok r at hr;simp only [ok.injEq] at hr;rw [← hr] at h;simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨hdiv',hquot'⟩:=h
    refine ⟨carry,?_,?_,?_⟩
    · rw [← hdiv']
      simpa using hE
    · rw [← hdiv',← hquot']
      simp
    · rw [← hquot']
  | succ e ih =>
    unfold math.u256_math.U256Muldiv.div_loop1 at h;unfold loop at h;obtain ⟨r,hr,h⟩:=q89 h;unfold math.u256_math.U256Muldiv.div_loop1.body at hr;obtain ⟨⟨o,iter1⟩,ho,hr⟩:=q80 (q17 iter) hr;rw [if_pos (by omega)] at ho
    obtain ⟨jUsize,ho_some,hj_val,hiter1⟩:=ho;change o=some jUsize at ho_some;rw [ho_some] at hr;obtain ⟨quotient1,dividend1,carry1,hdivloop,hr_cont⟩:∃quotient1 dividend1 carry1,math.u256_math.div_loop jUsize numd dividend carry divisor quotient=ok ((quotient1,dividend1),carry1)∧r=ControlFlow.cont (iter1,dividend1,quotient1,carry1):=by
      obtain ⟨⟨⟨quotient1,dividend1⟩,carry1⟩,hdivloop,hr⟩:=q89 hr
      refine ⟨quotient1,dividend1,carry1,hdivloop,?_⟩
      simpa [ok.injEq] using hr.symm
    rw [hr_cont] at h;have hj:jUsize.val=e:=by omega
    have hqword:word quotient e=0:=hQwords e (by omega)
    obtain ⟨qf,hqf_lt,hEq1,hE1lt,hQ1⟩:=q88 jUsize numd e t hj ht ht2 ht4 (by omega)
        dividend divisor quotient carry hVlo hVhi hE hqword
        quotient1 dividend1 carry1 hdivloop
    have hiter1_start:iter1.iter.start.val=0:=by
      rw [hiter1];simp [hstart]
    have hiter1_end:iter1.iter.end.val=e:=by
      rw [hiter1];simp [hj]
    have hQ1words:∀idx:ℕ,idx < e → word quotient1 idx=0:=by
      intro idx hidx;rw [q41 quotient1 idx (by omega),hQ1]
      have hword_idx:word quotient idx=0:=hQwords idx (by omega)
      rw [q41 quotient idx (by omega)] at hword_idx
      have hpow:2^(64*e)=2^(64*idx)*2^(64*(e-idx)):=by
        rw [← q115]
        congr 2
        omega
      have hdiv_eq:(q148 quotient+qf*2^(64*e))/2^(64*idx)=q148 quotient/2^(64*idx)+qf*2^(64*(e-idx)):=by
        rw [hpow];have hfact:qf*(2^(64*idx)*2^(64*(e-idx)))=(qf*2^(64*(e-idx)))*2^(64*idx):=by ring
        rw [hfact,mul_comm (qf*2^(64*(e-idx))) (2^(64*idx)),Nat.add_mul_div_left _ _ (by positivity)]
      rw [hdiv_eq];have hmod_eq:(q148 quotient/2^(64*idx)+qf*2^(64*(e-idx)))%2^64=(q148 quotient/2^(64*idx))%2^64:=by
        have hge:64 ≤ 64*(e-idx):=by omega
        have hfact:qf*2^(64*(e-idx))=(qf*2^(64*(e-idx)-64))*2^64:=by
          conv_rhs=>rw [mul_assoc,← pow_add]
          congr 2
          omega
        rw [hfact,mul_comm (qf*2^(64*(e-idx)-64)) (2^64),Nat.add_mul_mod_self_left]
      rw [hmod_eq,hword_idx]
    have hloop:math.u256_math.U256Muldiv.div_loop1 iter1 divisor dividend1
        quotient1 numd carry1=ok (dividend',quotient'):=by
      unfold math.u256_math.U256Muldiv.div_loop1;exact h
    obtain ⟨carry',hE'lt,hEq2,hQle⟩:=ih iter1 hiter1_start hiter1_end (by omega) dividend1 quotient1 carry1
        hE1lt hQ1words hloop
    refine ⟨carry',hE'lt,?_,?_⟩
    · have hscaled:(q148 quotient'-q148 quotient)*q148 divisor=(q148 quotient'-q148 quotient1)*q148 divisor +
            qf*q148 divisor*2^(64*e):=by
        have hQdiff:q148 quotient'-q148 quotient=(q148 quotient'-q148 quotient1)+qf*2^(64*e):=by
          omega
        rw [hQdiff]
        ring
      have key:∀E E1 E' Qdiff Q1diff qcVBj:ℕ,E=E1+qcVBj → E1=E'+Q1diff → Qdiff=Q1diff+qcVBj → E=E'+Qdiff:=by intro _ _ _ _ _ _ h1 h2 h3;omega
      exact key _ _ _ _ _ _ hEq1 hEq2 hscaled
    · omega
lemma q95 {rem low S A:ℕ} (hrem:rem < A) (hA:A*S=2^64) (hlow:low < 2^192) (hS:S < 2^64) (hSpos:0 < S):rem*S*2^192+low*S < 2^256:=by
  have h1:rem*S < 2^64:=by
    have hmul:=(Nat.mul_lt_mul_right hSpos).mpr hrem;omega
  have h2:low*S < 2^192*2^64:=Nat.mul_lt_mul'' hlow hS;nlinarith [h1,h2,hrem,hA,hlow,hS,hSpos]
lemma q77 {N D S Q E':ℕ} (hS:0 < S) (hD:0 < D) (hEq:N*S=E'+Q*(D*S)) (hLt:E' < D*S):Q=N/D∧E'=(N%D)*S:=by
  have hQle:Q*D ≤ N:=by
    by_contra hcon
    push Not at hcon
    have hmul:N*S < Q*D*S:=(Nat.mul_lt_mul_right hS).mpr hcon;have hfact:Q*(D*S)=Q*D*S:=by ring
    omega
  have hQlt:N < (Q+1)*D:=by
    by_contra hcon
    push Not at hcon
    have hmul:(Q+1)*D*S ≤ N*S:=Nat.mul_le_mul_right _ hcon;have hfact1:(Q+1)*D*S=Q*(D*S)+D*S:=by ring
    omega
  have hQeq:Q=N/D:=by
    exact (Nat.div_eq_of_lt_le (by
      have hfact:(Q+1)*D=Q*D+D:=by ring
      omega) (by omega)).symm
  refine ⟨hQeq,?_⟩
  have hdecomp:=Nat.div_add_mod N D;have hfact:(N%D)*S=N*S-Q*(D*S):=by
    rw [← hQeq] at hdecomp;have h1:N*S=(D*Q+N%D)*S:=by rw [hdecomp]
    have h2:(D*Q+N%D)*S=Q*(D*S)+(N%D)*S:=by ring
    omega
  omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem q74 (n d q r:U256) (return_remainder:Bool) (h:math.u256_math.U256Muldiv.div n d return_remainder=ok (q,r)):q148 q=q148 n/q148 d∧q148 r=(if return_remainder then q148 n%q148 d else 0):=by
  have hstep_lo_u128_spec:=@q73;have hstep_lo_spec:=@q144;have hstep_hi_spec:=@q141;have hstep_hi_lo_spec:=@q112;have hstep_new_spec:=@q128;have hstep_copy_spec:=@q122;have hstep_get_word_spec:=@q67;have hstep_get_word_u128_spec:=@q22;have hstep_update_word_spec:=@q32;have hstep_rev_range_next_spec:=@q17;have hstep_num_words_spec:=@q57;unfold math.u256_math.U256Muldiv.div at h;obtain ⟨dividend,hdividend,hrest⟩:=q80 (q122 n) h;rw [hdividend] at hrest;clear dividend hdividend;obtain ⟨quotient0,hquotient0,hrest⟩:=q80
    (q128 0#u128 0#u128) hrest
  simp at hquotient0
  obtain ⟨ndvd,hndvd,hrest⟩:=q80 (q57 n) hrest;obtain ⟨ndvs,hndvs,h⟩:=q80 (q57 d) hrest;obtain ⟨hndvd_le,hndvd_lt,hndvd_zero,hndvd_ge⟩:=hndvd;obtain ⟨hndvs_le,hndvs_lt,hndvs_zero,hndvs_ge⟩:=hndvs;have hndvs_pos:0 < ndvs.val:=by
    by_contra hcon
    have hndvs0:ndvs.val=0:=by omega
    have hndvs_eq:ndvs=0#usize:=by
      apply UScalar.eq_of_val_eq
      simp [hndvs0]
    rw [hndvs_eq] at h;simp [massert] at h
  have hndvs_ne:¬ndvs=0#usize:=by
    intro hcon;have:ndvs.val=0:=by rw [hcon];rfl
    omega
  simp only [massert,if_pos hndvs_ne,Bind.bind,bind_ok] at h;have hd_pos:0 < q148 d:=by
    have hge:=hndvs_ge hndvs_pos;have hpow:0 < 2^(64*(ndvs.val-1)):=by positivity
    omega
  by_cases hndvd0:ndvd=0#usize
  · rw [if_pos hndvd0] at h
    simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;have hn0:q148 n=0:=hndvd_zero (by rw [hndvd0];rfl)
    simp [hquotient0,hn0]
  · rw [if_neg hndvd0] at h
    have hndvd_pos:0 < ndvd.val:=by
      by_contra hcon
      have:ndvd.val=0:=by omega
      apply hndvd0
      apply UScalar.eq_of_val_eq
      simp [this]
    by_cases hlt_words:ndvd < ndvs
    · rw [if_pos hlt_words] at h
      have hnd:q148 n < q148 d:=by
        have h1:q148 n < 2^(64*ndvd.val):=hndvd_lt;have h2:2^(64*ndvd.val) ≤ 2^(64*(ndvs.val-1)):=by
          apply Nat.pow_le_pow_right (by norm_num)
          have hlt_val:ndvd.val < ndvs.val:=hlt_words;omega
        have h3:=hndvs_ge hndvs_pos;omega
      by_cases hret:return_remainder
      · rw [if_pos hret] at h
        simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hquotient0,hret,Nat.div_eq_of_lt hnd,Nat.mod_eq_of_lt hnd]
      · have hret_false:return_remainder=false:=by
          cases return_remainder with
          | false=>rfl
          | true=>exact absurd rfl hret
        rw [if_neg (by simp [hret_false])] at h
        simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hquotient0,hret_false,Nat.div_eq_of_lt hnd]
    · rw [if_neg hlt_words] at h
      have hge_words:ndvs.val ≤ ndvd.val:=by
        by_contra hcon
        apply hlt_words
        show ndvd.val < ndvs.val;omega
      by_cases hndvd_lt3:ndvd < 3#usize
      · rw [if_pos hndvd_lt3] at h
        have hndvd_le2:ndvd.val ≤ 2:=by
          have:ndvd.val < 3:=hndvd_lt3;omega
        have hn128:q148 n < 2^128:=by
          have h1:(2:ℕ)^(64*ndvd.val) ≤ 2^128:=by
            apply Nat.pow_le_pow_right (by norm_num)
            omega
          omega
        have hd128:q148 d < 2^128:=by
          have h1:(2:ℕ)^(64*ndvs.val) ≤ 2^128:=by
            apply Nat.pow_le_pow_right (by norm_num)
            omega
          omega
        obtain ⟨rres,hrres,h⟩:=q80 (q25 n hn128) h;obtain ⟨u,hr_eq,hu⟩:=hrres;rw [hr_eq] at h;obtain ⟨dividend1x,hdividend1,h⟩:=q80
          (show core.result.Result.unwrap errors.ErrorCode.Insts.CoreFmtDebug (core.result.Result.Ok u)⦃z=>z=u⦄ by
            simp [core.result.Result.unwrap]) h
        rw [hdividend1] at h;clear dividend1x hdividend1;obtain ⟨rres1,hrres1,h⟩:=q80
          (q25 d hd128) h
        obtain ⟨v,hr1_eq,hv⟩:=hrres1;rw [hr1_eq] at h;obtain ⟨divisor1x,hdivisor1,h⟩:=q80
          (show core.result.Result.unwrap errors.ErrorCode.Insts.CoreFmtDebug (core.result.Result.Ok v)⦃z=>z=v⦄ by
            simp [core.result.Result.unwrap]) h
        rw [hdivisor1] at h;clear divisor1x hdivisor1;obtain ⟨quotient1,hquotient1,h⟩:=q80
          (u128_div_spec' (a:=u) (b:=v) (by rw [hv];omega)) h
        rw [hu,hv] at hquotient1
        by_cases hret:return_remainder
        · rw [if_pos hret] at h
          obtain ⟨remainder,hremainder,h⟩:=q80
            (U128.rem_spec u (by rw [hv];omega)) h
          rw [hu,hv] at hremainder;obtain ⟨um,hum,h⟩:=q80 (q128 0#u128 quotient1) h;obtain ⟨um1,hum1,h⟩:=q80 (q128 0#u128 remainder) h;simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hum,hum1,hquotient1,hremainder,hret]
        · have hret_false:return_remainder=false:=by
            cases return_remainder with
            | false=>rfl
            | true=>exact absurd rfl hret
          rw [if_neg (by simp [hret_false])] at h
          obtain ⟨um,hum,h⟩:=q80 (q128 0#u128 quotient1) h;simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hum,hquotient0,hquotient1,hret_false]
      · rw [if_neg hndvd_lt3] at h
        by_cases hndvs1:ndvs=1#usize
        · rw [if_pos hndvs1] at h
          obtain ⟨iter,hiter,h⟩:=q80
            (show core.iter.traits.iterator.Iterator.rev.trait_default (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨0#usize,ndvd⟩⦃z=>z.iter.start.val=0∧z.iter.end.val=ndvd.val⦄ by
              apply Aeneas.Std.WP.spec_mono
                (core.iter.traits.iterator.Iterator.rev.trait_default.spec _ _ _)
              intro z hz;simp [hz]) h
          obtain ⟨hiter_start,hiter_end⟩:=hiter;have hword0_pos:0 < word d 0:=by
            have hge:=hndvs_ge hndvs_pos;have hndvs_val:ndvs.val=1:=by rw [hndvs1];rfl
            rw [hndvs_val] at hge;simp at hge;have hword0:word d 0=q148 d:=by
              rw [q41 d 0 (by norm_num)]
              simp [Nat.mod_eq_of_lt (by
                have h1:q148 d < 2^(64*ndvs.val):=hndvs_lt;rw [hndvs_val] at h1;simpa using h1)]
            omega
          obtain ⟨⟨quotient1,k⟩,hschool_eq0,hschool⟩:=q61 (q59 n d quotient0 ndvd.val hword0_pos (q135 d 0 (by norm_num)) hndvd_lt hndvd_le hquotient0 iter hiter_start hiter_end)
          rw [hschool_eq0] at h;simp only [Bind.bind,bind_ok] at h;change (if return_remainder=true then do
              let um ← math.u256_math.U256Muldiv.new 0#u128 k
              ok (quotient1,um)
            else ok (quotient1,quotient0))=ok (q,r) at h
          obtain ⟨hschool_eq,hk_lt⟩:=hschool
          dsimp only at hschool_eq hk_lt
          have hval_d_word0:q148 d=word d 0:=by
            have hndvs_val:ndvs.val=1:=by rw [hndvs1];rfl
            rw [q41 d 0 (by norm_num)]
            simp [Nat.mod_eq_of_lt (by
              have h1:q148 d < 2^(64*ndvs.val):=hndvs_lt;rw [hndvs_val] at h1;simpa using h1)]
          have hq_eq:q148 quotient1=q148 n/q148 d:=by
            rw [hval_d_word0];have hle:q148 quotient1*word d 0 ≤ q148 n:=by omega
            have hlt:q148 n < (q148 quotient1+1)*word d 0:=by
              have hfact:(q148 quotient1+1)*word d 0=q148 quotient1*word d 0+word d 0:=by ring
              omega
            exact (Nat.div_eq_of_lt_le hle hlt).symm
          have hk_eq:k.val=q148 n%q148 d:=by
            rw [hval_d_word0];have hdecomp:=Nat.div_add_mod (q148 n) (word d 0);have hcomm:word d 0*(q148 n/word d 0)=q148 quotient1*word d 0:=by
              rw [hval_d_word0] at hq_eq;rw [← hq_eq]
              ring
            omega
          by_cases hret:return_remainder
          · rw [if_pos hret] at h
            obtain ⟨um,hum,h⟩:=q80 (q128 0#u128 k) h;simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hum,hq_eq,hk_eq,hret]
          · have hret_false:return_remainder=false:=by
              cases return_remainder with
              | false=>rfl
              | true=>exact absurd rfl hret
            rw [if_neg (by simp [hret_false])] at h
            simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hquotient0,hq_eq,hret_false]
        · rw [if_neg hndvs1] at h
          have ht2:2 ≤ ndvs.val:=by
            by_contra hcon
            apply hndvs1
            apply UScalar.eq_of_val_eq
            show ndvs.val=1;clear*- hcon hndvs_pos;omega
          have hndvd_ge3:3 ≤ ndvd.val:=by
            have:¬ndvd.val < 3:=hndvd_lt3;omega
          obtain ⟨i,hi,h⟩:=q80
            (usize_sub_spec' (a:=ndvs) (b:=1#usize) (by show (1:ℕ) ≤ ndvs.val;omega)) h
          have hi_val:i.val=ndvs.val-1:=by
            have h1v:(1#usize).val=1:=rfl;omega
          obtain ⟨i1,hi1,h⟩:=q80
            (q67 d i (by omega)) h
          rw [hi_val] at hi1;have htop_pos:0 < word d (ndvs.val-1):=by
            rw [q41 d (ndvs.val-1) (by omega)]
            have hge:=hndvs_ge hndvs_pos;have hdiv_pos:0 < q148 d/2^(64*(ndvs.val-1)):=Nat.div_pos hge (by positivity)
            have hdiv_lt:q148 d/2^(64*(ndvs.val-1)) < 2^64:=by
              apply Nat.div_lt_of_lt_mul
              have hpow:2^(64*(ndvs.val-1))*2^64=2^(64*ndvs.val):=by
                rw [← q98]
                congr 2
                omega
              omega
            rw [Nat.mod_eq_of_lt hdiv_lt];exact hdiv_pos
          obtain ⟨s,hs,h⟩:=q80
            (q19 i1 (by rw [hi1];omega)) h
          obtain ⟨hs_lt,hs_ge,hs_lt_top⟩:=hs;rw [hi1] at hs_ge hs_lt_top;obtain ⟨i2,hi2,h⟩:=q80
            (usize_sub_spec' (a:=ndvd) (b:=1#usize) (by show (1:ℕ) ≤ ndvd.val;omega)) h
          have hi2_val:i2.val=ndvd.val-1:=by
            have h1v:(1#usize).val=1:=rfl;omega
          obtain ⟨i3,hi3,h⟩:=q80
            (q67 n i2 (by omega)) h
          rw [hi2_val] at hi3;have htopn_pos:0 < word n (ndvd.val-1):=by
            rw [q41 n (ndvd.val-1) (by omega)]
            have hge:=hndvd_ge hndvd_pos;have hdiv_pos:0 < q148 n/2^(64*(ndvd.val-1)):=Nat.div_pos hge (by positivity)
            have hdiv_lt:q148 n/2^(64*(ndvd.val-1)) < 2^64:=by
              apply Nat.div_lt_of_lt_mul
              have hpow:2^(64*(ndvd.val-1))*2^64=2^(64*ndvd.val):=by
                rw [← q98]
                congr 2
                omega
              omega
            rw [Nat.mod_eq_of_lt hdiv_lt];exact hdiv_pos
          obtain ⟨b,hb,h⟩:=q80
            (q19 i3 (by rw [hi3];omega)) h
          obtain ⟨hb_lt,hb_ge,hb_lt_top⟩:=hb;rw [hi3] at hb_ge hb_lt_top;obtain ⟨⟨dividend1,carrySpace⟩,hpair_eq,hpair⟩:=q61
            (show (if ndvd=math.u256_math.NUM_WORDS then
                if b < s then do
                  let i4 ← Array.index_usize n.items i2
                  let i5 ← math.u256_math.U64_RESOLUTION-s
                  let dividend_carry_space1 ← i4 >>> i5
                  ok (n,dividend_carry_space1)
                else ok (n,0#u64)
              else ok (n,0#u64))⦃p=>p.1=n∧p.2.val=(if ndvd.val=4∧b.val < s.val then
                  word n 3/2^(64-s.val) else 0)⦄ by
              by_cases hndvd4:ndvd.val=4
              · have hndvd_eq:ndvd=math.u256_math.NUM_WORDS:=by
                  apply UScalar.eq_of_val_eq
                  simp [hndvd4,math.u256_math.NUM_WORDS]
                rw [if_pos hndvd_eq]
                by_cases hbs:b.val < s.val
                · have hbs':b < s:=hbs
                  rw [if_pos hbs']
                  refine Aeneas.Std.WP.spec_bind
                    (show Array.index_usize n.items i2⦃z=>z.val=word n 3⦄ by
                      obtain ⟨a1,a2,a3,a4,harr⟩:=q149 n;unfold Array.index_usize;simp [harr,hi2_val,hndvd4,word]) ?_
                  intro i4 hi4
                  refine Aeneas.Std.WP.spec_bind
                    (show (math.u256_math.U64_RESOLUTION-s)⦃z=>z.val=64-s.val⦄ by
                      unfold math.u256_math.U64_RESOLUTION
                      step*) ?_
                  intro i5 hi5
                  refine Aeneas.Std.WP.spec_bind
                    (show (i4 >>> i5)⦃z=>z.val=word n 3/2^(64-s.val)⦄ by
                      step*) ?_
                  intro carry1 hcarry1;simp only [WP.spec_ok]
                  refine ⟨trivial,?_⟩
                  rw [hcarry1,if_pos ⟨hndvd4,hbs⟩]
                · have hbs':¬b < s:=fun hcon=>hbs hcon
                  rw [if_neg hbs'];simp only [WP.spec_ok]
                  refine ⟨trivial,?_⟩
                  rw [if_neg (by omega)]
                  rfl
              · have hndvd_ne:¬ndvd=math.u256_math.NUM_WORDS:=by
                  intro hcon
                  apply hndvd4
                  have:ndvd.val=4:=by
                    rw [hcon];simp [math.u256_math.NUM_WORDS]
                  exact this
                rw [if_neg hndvd_ne];simp only [WP.spec_ok]
                refine ⟨trivial,?_⟩
                rw [if_neg (by omega)]
                rfl)
          rw [hpair_eq] at h;simp only [Bind.bind,bind_ok] at h;obtain ⟨hdividend1,hcarrySpace⟩:=hpair;change dividend1=n at hdividend1;rw [hdividend1] at h;clear hdividend1 hpair_eq;change (do
            let dividend2 ← math.u256_math.U256Muldiv.shift_left n s
            let divisor1 ← math.u256_math.U256Muldiv.shift_left d s
            let i4 ← ndvd-ndvs
            let i5 ← i4+1#usize
            let iter ← core.iter.traits.iterator.Iterator.rev.trait_default
                (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
                (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨0#usize,i5⟩
            let (dividend3,quotient1) ← math.u256_math.U256Muldiv.div_loop1 iter divisor1 dividend2
                quotient0 ndvs carrySpace
            if return_remainder=true then do
              let dividend4 ← math.u256_math.U256Muldiv.shift_right dividend3 s
              ok (quotient1,dividend4)
            else ok (quotient1,quotient0))=ok (q,r) at h
          obtain ⟨dividend2,hdividend2,h⟩:=q80
            (q42 n s hs_lt) h
          obtain ⟨divisor1,hdivisor1,h⟩:=q80
            (q42 d s hs_lt) h
          obtain ⟨i4,hi4,h⟩:=q80
            (usize_sub_spec' (a:=ndvd) (b:=ndvs) (by omega)) h
          have hi4_val:i4.val=ndvd.val-ndvs.val:=hi4;obtain ⟨i5,hi5,h⟩:=q80
            (usize_add_spec' (a:=i4) (b:=1#usize) (by
              have h1v:(1#usize).val=1:=rfl;omega)) h
          have hi5_val:i5.val=ndvd.val-ndvs.val+1:=by
            have h1v:(1#usize).val=1:=rfl;omega
          obtain ⟨iter,hiter,h⟩:=q80
            (show core.iter.traits.iterator.Iterator.rev.trait_default (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨0#usize,i5⟩⦃z=>z.iter.start.val=0∧z.iter.end.val=ndvd.val-ndvs.val+1⦄ by
              apply Aeneas.Std.WP.spec_mono
                (core.iter.traits.iterator.Iterator.rev.trait_default.spec _ _ _)
              intro z hz;simp [hz,hi5_val]) h
          obtain ⟨hiter_start,hiter_end⟩:=hiter;obtain ⟨⟨dividend3,quotient1⟩,hloop_eq,h⟩:=q89 h;change (if return_remainder=true then do
              let dividend4 ← math.u256_math.U256Muldiv.shift_right dividend3 s
              ok (quotient1,dividend4)
            else ok (quotient1,quotient0))=ok (q,r) at h
          have htop_decomp:q148 d=word d (ndvs.val-1)*2^(64*(ndvs.val-1)) +
                q148 d%2^(64*(ndvs.val-1)):=by
            have hdiv_eq:q148 d/2^(64*(ndvs.val-1))=word d (ndvs.val-1):=by
              rw [q41 d (ndvs.val-1) (by omega)]
              have hdiv_lt:q148 d/2^(64*(ndvs.val-1)) < 2^64:=by
                apply Nat.div_lt_of_lt_mul
                have hpow:2^(64*(ndvs.val-1))*2^64=2^(64*ndvs.val):=by
                  rw [← q98]
                  congr 2
                  omega
                omega
              rw [Nat.mod_eq_of_lt hdiv_lt]
            have h:=Nat.div_add_mod (q148 d) (2^(64*(ndvs.val-1)));rw [hdiv_eq] at h;have hcomm:2^(64*(ndvs.val-1))*word d (ndvs.val-1)=word d (ndvs.val-1)*2^(64*(ndvs.val-1)):=by ring
            omega
          have hlow_lt:q148 d%2^(64*(ndvs.val-1)) < 2^(64*(ndvs.val-1)):=Nat.mod_lt _ (by positivity)
          have hVeq:q148 divisor1=q148 d*2^s.val:=by
            rw [hdivisor1,Nat.mod_eq_of_lt];have h1:q148 d*2^s.val < 2^(64*ndvs.val):=by
              have htop_le:word d (ndvs.val-1) ≤ 2^(64-s.val)-1:=by
                omega
              have hscaled1:word d (ndvs.val-1) *
                  2^(64*(ndvs.val-1))*2^s.val ≤ (2^(64-s.val)-1)*2^(64*(ndvs.val-1))*2^s.val:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htop_le)
              have hscaled2:q148 d%2^(64*(ndvs.val-1))*2^s.val < 2^(64*(ndvs.val-1))*2^s.val:=(Nat.mul_lt_mul_right (by positivity)).mpr hlow_lt
              have hfact:(2^(64-s.val)-1) *
                  2^(64*(ndvs.val-1))*2^s.val +
                  2^(64*(ndvs.val-1))*2^s.val=2^(64*ndvs.val):=by
                have hpow1:2^(64-s.val)*2^s.val=2^64:=by
                  rw [← pow_add]
                  congr 1
                  omega
                have hpow2:2^(64*(ndvs.val-1))*2^64=2^(64*ndvs.val):=by
                  rw [← q98]
                  congr 2
                  omega
                have hpos:0 < (2:ℕ)^(64-s.val):=by positivity
                calc (2^(64-s.val)-1)*2^(64*(ndvs.val-1))*2^s.val +
                      2^(64*(ndvs.val-1))*2^s.val=2^(64-s.val)*2^(64*(ndvs.val-1))*2^s.val:=by
                      have h1:(2^(64-s.val)-1)+1=2^(64-s.val):=by
                        omega
                      have h2:(2^(64-s.val)-1)*2^(64*(ndvs.val-1)) *
                          2^s.val+2^(64*(ndvs.val-1))*2^s.val=((2^(64-s.val)-1)+1) *
                            2^(64*(ndvs.val-1))*2^s.val:=by ring
                      rw [h2,h1]
                  _=2^(64*ndvs.val):=by
                      have hcomm:2^(64-s.val)*2^(64*(ndvs.val-1)) *
                          2^s.val=2^(64*(ndvs.val-1)) *
                            (2^(64-s.val)*2^s.val):=by ring
                      rw [hcomm,hpow1,hpow2]
              have hDscaled:q148 d*2^s.val=word d (ndvs.val-1)*2^(64*(ndvs.val-1))*2^s.val +
                    q148 d%2^(64*(ndvs.val-1))*2^s.val:=by
                conv_lhs=>rw [htop_decomp]
                ring
              omega
            have h2:(2:ℕ)^(64*ndvs.val) ≤ 2^256:=by
              apply Nat.pow_le_pow_right (by norm_num)
              omega
            omega
          have hVhi:q148 divisor1 < 2^(64*ndvs.val):=by
            rw [hVeq];have htop_le:word d (ndvs.val-1) ≤ 2^(64-s.val)-1:=by
              omega
            have hscaled1:word d (ndvs.val-1) *
                2^(64*(ndvs.val-1))*2^s.val ≤ (2^(64-s.val)-1)*2^(64*(ndvs.val-1))*2^s.val:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htop_le)
            have hscaled2:q148 d%2^(64*(ndvs.val-1))*2^s.val < 2^(64*(ndvs.val-1))*2^s.val:=(Nat.mul_lt_mul_right (by positivity)).mpr hlow_lt
            have hfact:(2^(64-s.val)-1) *
                2^(64*(ndvs.val-1))*2^s.val +
                2^(64*(ndvs.val-1))*2^s.val=2^(64*ndvs.val):=by
              have hpow1:2^(64-s.val)*2^s.val=2^64:=by
                rw [← pow_add]
                congr 1
                omega
              have hpow2:2^(64*(ndvs.val-1))*2^64=2^(64*ndvs.val):=by
                rw [← q98]
                congr 2
                omega
              have hpos:0 < (2:ℕ)^(64-s.val):=by positivity
              calc (2^(64-s.val)-1)*2^(64*(ndvs.val-1))*2^s.val +
                    2^(64*(ndvs.val-1))*2^s.val=2^(64-s.val)*2^(64*(ndvs.val-1))*2^s.val:=by
                    have h1:(2^(64-s.val)-1)+1=2^(64-s.val):=by
                      omega
                    have h2:(2^(64-s.val)-1)*2^(64*(ndvs.val-1)) *
                        2^s.val+2^(64*(ndvs.val-1))*2^s.val=((2^(64-s.val)-1)+1) *
                          2^(64*(ndvs.val-1))*2^s.val:=by ring
                    rw [h2,h1]
                _=2^(64*ndvs.val):=by
                    have hcomm:2^(64-s.val)*2^(64*(ndvs.val-1)) *
                        2^s.val=2^(64*(ndvs.val-1)) *
                          (2^(64-s.val)*2^s.val):=by ring
                    rw [hcomm,hpow1,hpow2]
            have hDscaled:q148 d*2^s.val=word d (ndvs.val-1)*2^(64*(ndvs.val-1))*2^s.val +
                  q148 d%2^(64*(ndvs.val-1))*2^s.val:=by
              conv_lhs=>rw [htop_decomp]
              ring
            omega
          have hVlo:2^(64*ndvs.val)/2 ≤ q148 divisor1:=by
            rw [hVeq];have hscaled:2^(63-s.val)*2^(64*(ndvs.val-1))*2^s.val ≤ q148 d*2^s.val:=by
              have h1:word d (ndvs.val-1)*2^(64*(ndvs.val-1)) ≤ q148 d:=by omega
              have h2:2^(63-s.val)*2^(64*(ndvs.val-1)) ≤ word d (ndvs.val-1)*2^(64*(ndvs.val-1)):=Nat.mul_le_mul_right _ hs_ge;exact Nat.mul_le_mul_right _ (le_trans h2 h1)
            have hfact:2^(63-s.val)*2^(64*(ndvs.val-1))*2^s.val=2^(64*ndvs.val)/2:=by
              have hpow1:2^(63-s.val)*2^s.val=2^63:=by
                rw [← pow_add]
                congr 1
                omega
              have hpow2:2^(64*ndvs.val)=(2^63*2^(64*(ndvs.val-1)))*2:=by
                have h1:2^(64*ndvs.val)=2^(64*(ndvs.val-1))*2^64:=by
                  rw [← q98]
                  congr 2
                  omega
                rw [h1]
                ring
              rw [hpow2,Nat.mul_div_cancel _ (by norm_num)]
              have hcomm:2^(63-s.val)*2^(64*(ndvs.val-1))*2^s.val=(2^(63-s.val)*2^s.val)*2^(64*(ndvs.val-1)):=by
                ring
              rw [hcomm,hpow1]
            omega
          have hEeq:carrySpace.val*2^256+q148 dividend2=q148 n*2^s.val:=by
            by_cases hcarry_case:ndvd.val=4∧b.val < s.val
            · rw [hcarrySpace,if_pos hcarry_case,hdividend2]
              have htopn_decomp:q148 n=word n 3*2^192+q148 n%2^192:=by
                have hdiv_eq:q148 n/2^192=word n 3:=by
                  rw [q41 n 3 (by norm_num)]
                  have hdiv_lt:q148 n/2^192 < 2^64:=by
                    apply Nat.div_lt_of_lt_mul
                    have h1:q148 n < 2^256:=q117 n;norm_num at h1 ⊢;omega
                  show q148 n/2^192=(q148 n/2^192)%2^64;rw [Nat.mod_eq_of_lt hdiv_lt]
                have h:=Nat.div_add_mod (q148 n) (2^192);rw [hdiv_eq] at h;omega
              have hlow3_lt:q148 n%2^192 < 2^192:=Nat.mod_lt _ (by positivity)
              have hword3_decomp:word n 3=(word n 3/2^(64-s.val))*2^(64-s.val) +
                    word n 3%2^(64-s.val):=by
                have h:=Nat.div_add_mod (word n 3) (2^(64-s.val));have hcomm:2^(64-s.val)*(word n 3/2^(64-s.val))=(word n 3/2^(64-s.val))*2^(64-s.val):=by ring
                omega
              have hrem_lt:word n 3%2^(64-s.val) < 2^(64-s.val):=Nat.mod_lt _ (by positivity)
              have hmod_eq:(q148 n*2^s.val)%2^256=(word n 3%2^(64-s.val))*2^s.val*2^192 +
                    (q148 n%2^192)*2^s.val:=by
                have hscaled:q148 n*2^s.val=(word n 3/2^(64-s.val))*2^256 +
                      ((word n 3%2^(64-s.val))*2^s.val*2^192+(q148 n%2^192)*2^s.val):=by
                  conv_lhs=>rw [htopn_decomp,hword3_decomp]
                  have hpow:2^(64-s.val)*2^s.val=2^64:=by
                    rw [← pow_add]
                    congr 1
                    omega
                  nlinarith [hpow]
                rw [hscaled,add_comm,mul_comm (word n 3/2^(64-s.val)) (2^256),Nat.add_mul_mod_self_left]
                apply Nat.mod_eq_of_lt
                have h1:(word n 3%2^(64-s.val))*2^s.val*2^192 < 2^64*2^192:=by
                  have h2:(word n 3%2^(64-s.val))*2^s.val < 2^64:=by
                    have hpow:2^(64-s.val)*2^s.val=2^64:=by
                      rw [← pow_add]
                      congr 1
                      omega
                    have hmul:=(Nat.mul_lt_mul_right (show 0 < 2^s.val by positivity)).mpr hrem_lt
                    omega
                  exact (Nat.mul_lt_mul_right (by positivity)).mpr h2
                have h2:(q148 n%2^192)*2^s.val < 2^192*2^64:=by
                  have h3:(2:ℕ)^s.val < 2^64:=Nat.pow_lt_pow_right (by norm_num) hs_lt
                  exact Nat.mul_lt_mul'' hlow3_lt h3
                have hpow:2^(64-s.val)*2^s.val=2^64:=by
                  rw [← pow_add]
                  congr 1
                  omega
                exact q95 hrem_lt hpow hlow3_lt
                  (Nat.pow_lt_pow_right (by norm_num) hs_lt) (by positivity)
              rw [hmod_eq];have hscaled:q148 n*2^s.val=(word n 3/2^(64-s.val))*2^256 +
                    ((word n 3%2^(64-s.val))*2^s.val*2^192+(q148 n%2^192)*2^s.val):=by
                conv_lhs=>rw [htopn_decomp,hword3_decomp]
                have hpow:2^(64-s.val)*2^s.val=2^64:=by
                  rw [← pow_add]
                  congr 1
                  omega
                nlinarith [hpow]
              omega
            · rw [hcarrySpace,if_neg hcarry_case,hdividend2]
              simp only [zero_mul,zero_add]
              apply Nat.mod_eq_of_lt
              by_cases hndvd4:ndvd.val=4
              · have hbs:s.val ≤ b.val:=by omega
                have htopn_lt:word n 3 < 2^(64-s.val):=by
                  have h1:word n 3 < 2^(64-b.val):=by
                    have hidx:ndvd.val-1=3:=by omega
                    rw [hidx] at hb_lt_top;exact hb_lt_top
                  have h2:(2:ℕ)^(64-b.val) ≤ 2^(64-s.val):=Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                have htopn_decomp:q148 n=word n 3*2^192+q148 n%2^192:=by
                  have hdiv_eq:q148 n/2^192=word n 3:=by
                    rw [q41 n 3 (by norm_num)]
                    have hdiv_lt:q148 n/2^192 < 2^64:=by
                      apply Nat.div_lt_of_lt_mul
                      have h1:q148 n < 2^256:=q117 n;norm_num at h1 ⊢;omega
                    show q148 n/2^192=(q148 n/2^192)%2^64;rw [Nat.mod_eq_of_lt hdiv_lt]
                  have h:=Nat.div_add_mod (q148 n) (2^192);rw [hdiv_eq] at h;have hcomm:2^192*word n 3=word n 3*2^192:=by ring
                  omega
                have hlow3_lt:q148 n%2^192 < 2^192:=Nat.mod_lt _ (by positivity)
                have hscaled:q148 n*2^s.val=word n 3*2^s.val*2^192 +
                      (q148 n%2^192)*2^s.val:=by
                  conv_lhs=>rw [htopn_decomp]
                  ring
                rw [hscaled];have h1:word n 3*2^s.val*2^192 < 2^64*2^192:=by
                  have h2:word n 3*2^s.val < 2^64:=by
                    have hpow:2^(64-s.val)*2^s.val=2^64:=by
                      rw [← pow_add]
                      congr 1
                      omega
                    have hmul:=(Nat.mul_lt_mul_right (show 0 < 2^s.val by positivity)).mpr htopn_lt
                    omega
                  exact (Nat.mul_lt_mul_right (by positivity)).mpr h2
                have h2:(q148 n%2^192)*2^s.val < 2^192*2^64:=by
                  have h3:(2:ℕ)^s.val < 2^64:=Nat.pow_lt_pow_right (by norm_num) hs_lt
                  exact Nat.mul_lt_mul'' hlow3_lt h3
                have hpow:2^(64-s.val)*2^s.val=2^64:=by
                  rw [← pow_add]
                  congr 1
                  omega
                exact q95 htopn_lt hpow hlow3_lt
                  (Nat.pow_lt_pow_right (by norm_num) hs_lt) (by positivity)
              · have hn_lt:q148 n < 2^192:=by
                  have h1:(2:ℕ)^(64*ndvd.val) ≤ 2^192:=by
                    apply Nat.pow_le_pow_right (by norm_num)
                    omega
                  omega
                have hs_pow:(2:ℕ)^s.val < 2^64:=Nat.pow_lt_pow_right (by norm_num) hs_lt
                have hmul:=Nat.mul_lt_mul'' hn_lt hs_pow;norm_num at hmul ⊢;omega
          have hElt:carrySpace.val*2^256+q148 dividend2 < q148 divisor1*2^(64*(ndvd.val-ndvs.val+1)):=by
            rw [hEeq,hVeq];have h1:q148 n < q148 d *
                2^(64*(ndvd.val-ndvs.val+1)):=by
              have hge:=hndvs_ge hndvs_pos;have hscaled:2^(64*(ndvs.val-1)) *
                  2^(64*(ndvd.val-ndvs.val+1)) ≤ q148 d*2^(64*(ndvd.val-ndvs.val+1)):=Nat.mul_le_mul_right _ hge
              have hpow:2^(64*(ndvs.val-1)) *
                  2^(64*(ndvd.val-ndvs.val+1))=2^(64*ndvd.val):=by
                rw [← q115]
                congr 2
                omega
              omega
            have hfact:q148 d*2^s.val *
                2^(64*(ndvd.val-ndvs.val+1))=(q148 d*2^(64*(ndvd.val-ndvs.val+1)))*2^s.val:=by
              ring
            rw [hfact];exact (Nat.mul_lt_mul_right (by positivity)).mpr h1
          have hQwords:∀idx:ℕ,idx < ndvd.val-ndvs.val+1 → word quotient0 idx=0:=by
            intro idx hidx;rw [q41 quotient0 idx (by omega),hquotient0]
            simp
          obtain ⟨carry',hE'lt,hEqOuter,-⟩:=q85 (ndvd.val-ndvs.val+1) ndvs.val iter
              hiter_start hiter_end (by omega) ht2 hndvs_le
              divisor1 dividend2 quotient0 ndvs rfl carrySpace
              hVlo hVhi hElt hQwords dividend3 quotient1 hloop_eq
          rw [hEeq,hVeq,hquotient0] at hEqOuter;simp at hEqOuter;have hE'lt':carry'.val*2^256+q148 dividend3 < q148 d*2^s.val:=by
            rwa [hVeq] at hE'lt
          obtain ⟨hQeq,hE'eq⟩:=q77 (by positivity) hd_pos
            hEqOuter hE'lt'
          by_cases hret:return_remainder
          · rw [if_pos hret] at h
            obtain ⟨dividend4,hdividend4,h⟩:=q80
              (q36 dividend3 s hs_lt) h
            simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;have hcarry'0:carry'.val=0:=by
              apply q15
              have h1:q148 d*2^s.val < 2^256:=by
                rw [← hVeq];have h2:q148 divisor1 < 2^(64*ndvs.val):=hVhi;have h3:(2:ℕ)^(64*ndvs.val) ≤ 2^256:=by
                  apply Nat.pow_le_pow_right (by norm_num)
                  omega
                exact lt_of_lt_of_le h2 h3
              exact lt_trans hE'lt' h1
            have hrem_eq:q148 dividend4=q148 n%q148 d:=by
              rw [hdividend4];have hval3:q148 dividend3=(q148 n%q148 d)*2^s.val:=by
                rw [hcarry'0] at hE'eq;simp only [zero_mul,zero_add] at hE'eq;exact hE'eq
              rw [hval3,Nat.mul_div_cancel _ (by positivity)]
            simp [hQeq,hrem_eq,hret]
          · have hret_false:return_remainder=false:=by
              cases return_remainder with
              | false=>rfl
              | true=>exact absurd rfl hret
            rw [if_neg (by simp [hret_false])] at h
            simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;simp [hquotient0,hQeq,hret_false]
abbrev Amt:=math.token_math.AmountDeltaU64
lemma q142 {ty} {x y z:UScalar ty} (h:x+y=ok z):z.val=x.val+y.val:=by
  have h2:=UScalar.add_equiv x y;rw [h] at h2;exact h2.2.1
lemma q146 {ty} {x y z:UScalar ty} (h:x-y=ok z):z.val=x.val-y.val∧y.val ≤ x.val:=by
  have h2:=UScalar.sub_equiv x y;rw [h] at h2;obtain ⟨h2a,h2b,-⟩:=h2;exact ⟨by omega,h2a⟩
lemma q140 {ty} {x y z:UScalar ty} (h:x*y=ok z):z.val=x.val*y.val:=by
  have h2:=UScalar.mul_equiv x y;change x.mul y=ok z at h;rw [h] at h2;exact h2.2.1
lemma q137 {α:Type} {m:Result α} {p:α → Prop} (z:α) (hm:m⦃p⦄) (h:m=ok z):p z:=by
  obtain ⟨z',hz',hp⟩:=q61 hm;rw [hz'] at h;simp only [ok.injEq] at h;subst h;exact hp
lemma q145 {a b c:U128} (h:a/b=ok c):c.val=a.val/b.val∧b.val ≠ 0:=by
  by_cases hb:b.val=0
  · exfalso
    have hb0:b=0#u128:=by apply UScalar.eq_of_val_eq;simp [hb]
    rw [hb0] at h;simp [UScalar.div,HDiv.hDiv] at h
  · exact ⟨q137 c (U128.div_spec a hb) h,hb⟩
lemma q139 {a b c:U128} (h:a%b=ok c):c.val=a.val%b.val∧b.val ≠ 0:=by
  by_cases hb:b.val=0
  · exfalso
    have hb0:b=0#u128:=by apply UScalar.eq_of_val_eq;simp [hb]
    rw [hb0] at h;simp [UScalar.rem,HMod.hMod] at h
  · exact ⟨q137 c (U128.rem_spec a hb) h,hb⟩
lemma q108 {a:U64} {c:U128} (h:lift (UScalar.cast .U128 a)=ok c):c.val=a.val:=by
  simp only [lift,ok.injEq] at h;rw [← h];show (BitVec.setWidth 128 a.bv).toNat=a.val;rw [BitVec.toNat_setWidth];exact Nat.mod_eq_of_lt (show a.val < 2^128 by scalar_tac)
lemma q109 {a:U16} {c:U128} (h:lift (UScalar.cast .U128 a)=ok c):c.val=a.val:=by
  simp only [lift,ok.injEq] at h;rw [← h];show (BitVec.setWidth 128 a.bv).toNat=a.val;rw [BitVec.toNat_setWidth];exact Nat.mod_eq_of_lt (show a.val < 2^128 by scalar_tac)
lemma q105 {a:U128} {c:U64} (h:lift (UScalar.cast .U64 a)=ok c):c.val=a.val%2^64:=by
  simp only [lift,ok.injEq] at h;rw [← h];show (BitVec.setWidth 64 a.bv).toNat=a.val%2^64;rw [BitVec.toNat_setWidth];rfl
lemma q124 {ty} {a:U128} {s:UScalar ty} {c:U128} (h:a >>> s=ok c):c.val=a.val/2^s.val:=by
  by_cases hs:s.val < 128
  · have hspec:=U128.ShiftRight_spec a s (by exact hs)
    have:=q137 c hspec h;simpa [Nat.shiftRight_eq_div_pow] using this.1
  · exfalso
    change UScalar.shiftRight_UScalar a s=ok c at h;unfold UScalar.shiftRight_UScalar UScalar.shiftRight at h;rw [if_neg (show ¬s.val < UScalarTy.U128.numBits from hs)] at h;exact absurd h (by simp)
lemma q114 {ty} {a:U128} {s:UScalar ty} {c:U128} (h:a <<< s=ok c):c.val=(a.val*2^s.val)%2^128∧s.val < 128:=by
  by_cases hs:s.val < 128
  · refine ⟨?_,hs⟩
    have hspec:=U128.ShiftLeft_spec a s (by exact hs)
    have:=q137 c hspec h;simpa [Nat.shiftLeft_eq,U128.size,U128.numBits] using this.1
  · exfalso
    change UScalar.shiftLeft_UScalar a s=ok c at h;unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft at h;rw [if_neg (show ¬s.val < UScalarTy.U128.numBits from hs)] at h;exact absurd h (by simp)
lemma q118 {a b c:U128} (h:lift (a &&& b)=ok c):c.val=a.val &&& b.val:=by
  simp only [lift,ok.injEq] at h;rw [← h];rfl
lemma q26 {a b:U128} {o:Option U128} (h:lift (U128.checked_mul a b)=ok o):(∀c,o=some c → c.val=a.val*b.val)∧(o=none → 2^128 ≤ a.val*b.val):=by
  simp only [lift,ok.injEq] at h;have hspec:=U128.checked_mul_bv_spec a b;rw [h] at hspec
  constructor
  · intro c hc
    rw [hc] at hspec;simpa using hspec.2.1
  · intro hc
    rw [hc] at hspec;have ha:a.val < 2^128:=by scalar_tac
    have hb:b.val < 2^128:=by scalar_tac
    simp [U128.max,U128.numBits] at hspec
    omega
lemma q30 {a b:U128} {o:Option U128} (h:lift (U128.checked_add a b)=ok o):(∀c,o=some c → c.val=a.val+b.val)∧(o=none → 2^128 ≤ a.val+b.val):=by
  simp only [lift,ok.injEq] at h;have hspec:=U128.checked_add_bv_spec a b;rw [h] at hspec
  constructor
  · intro c hc
    rw [hc] at hspec;simpa using hspec.2.1
  · intro hc
    rw [hc] at hspec;simp [U128.max,U128.numBits] at hspec;omega
lemma q28 {a b:U128} {o:Option U128} (h:lift (U128.checked_sub a b)=ok o):(∀c,o=some c → c.val=a.val-b.val∧b.val ≤ a.val)∧(o=none → a.val < b.val):=by
  simp only [lift,ok.injEq] at h;have hspec:=U128.checked_sub_bv_spec a b;rw [h] at hspec
  constructor
  · intro c hc
    rw [hc] at hspec;obtain ⟨h1,h2,-⟩:=hspec;exact ⟨h2,h1⟩
  · intro hc
    rw [hc] at hspec;omega
lemma try_from128_64' {a:U128}
    {r:core.result.Result U64 core.num.error.TryFromIntError}
    (h:U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from a=ok r):(∀c,r=.Ok c → c.val=a.val)∧(∀e,r=.Err e → 2^64 ≤ a.val):=by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    core.num.tryFromUScalar at h
  split at h
  · rename_i hb
    simp only [ok.injEq] at h
    constructor
    · intro c hc
      rw [← h] at hc
      injection hc with hc1
      rw [← hc1];have hb':a.val < 2^64:=by
        simp [U64.max,U64.numBits] at hb
        omega
      show (BitVec.setWidth 64 a.bv).toNat=a.val;rw [BitVec.toNat_setWidth];exact Nat.mod_eq_of_lt hb'
    · intro e he
      rw [← h] at he
      injection he
  · rename_i hb
    simp only [ok.injEq] at h
    constructor
    · intro c hc
      rw [← h] at hc
      injection hc
    · intro e he
      simp [U64.max,U64.numBits] at hb
      omega
lemma q106 {x c:U128} (h:U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x=ok c):c.val=x.val/2^64:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 at h;simp only [math.u256_math.U64_RESOLUTION] at h;have:=q124 h;simpa using this
lemma q130 {hi lo:U64} {z:U128} (h:math.u256_math.hi_lo hi lo=ok z):z.val=hi.val*2^64+lo.val:=by
  unfold math.u256_math.hi_lo at h;obtain ⟨i,hi1,h⟩:=q89 h;obtain ⟨i1,hi2,h⟩:=q89 h;obtain ⟨i2,hi3,h⟩:=q89 h;simp only [ok.injEq] at h;have e1:i.val=hi.val:=q108 hi1;have e3:i2.val=lo.val:=q108 hi3;simp only [math.u256_math.U64_RESOLUTION] at hi2;have e2:=q114 hi2;have hhi:hi.val < 2^64:=by scalar_tac
  have hlo:lo.val < 2^64:=by scalar_tac
  rw [← h];show (i1.bv ||| i2.bv).toNat=hi.val*2^64+lo.val;rw [BitVec.toNat_or];simp only [UScalar.bv_toNat];have e2':i1.val=hi.val*2^64%2^128:=by simp [e2.1,e1]
  rw [e2',e3];have hlt:hi.val*2^64 < 2^128:=by nlinarith
  rw [Nat.mod_eq_of_lt hlt,Nat.mul_comm hi.val (2^64)];exact (Nat.two_pow_add_eq_or_of_lt hlo hi.val).symm
lemma q91 {x y:U128} {w:U256} (h:math.u256_math.mul_u256 x y=ok w):q148 w=x.val*y.val:=by
  unfold math.u256_math.mul_u256 at h;obtain ⟨i,h1,h⟩:=q89 h;obtain ⟨i1,h2,h⟩:=q89 h;obtain ⟨c0,h3,h⟩:=q89 h;obtain ⟨i2,h4,h⟩:=q89 h;obtain ⟨a1,h5,h⟩:=q89 h;obtain ⟨i3,h6,h⟩:=q89 h;obtain ⟨b0,h7,h⟩:=q89 h;obtain ⟨i4,h8,h⟩:=q89 h;obtain ⟨i5,h9,h⟩:=q89 h;obtain ⟨i6,h10,h⟩:=q89 h;obtain ⟨i7,h11,h⟩:=q89 h;obtain ⟨c1,h12,h⟩:=q89 h;obtain ⟨i8,h13,h⟩:=q89 h;obtain ⟨i9,h14,h⟩:=q89 h;obtain ⟨c01,h15,h⟩:=q89 h;obtain ⟨i10,h16,h⟩:=q89 h;obtain ⟨i11,h17,h⟩:=q89 h;obtain ⟨i12,h18,h⟩:=q89 h;obtain ⟨i13,h19,h⟩:=q89 h;obtain ⟨i14,h20,h⟩:=q89 h;obtain ⟨i15,h21,h⟩:=q89 h;obtain ⟨c11,h22,h⟩:=q89 h;have e1:i.val=x.val%2^64:=q137 i (q73 x) h1;have e2:i1.val=y.val%2^64:=q137 i1 (q73 y) h2;have e3:c0.val=i.val*i1.val:=q140 h3;have e4:i2.val=y.val/2^64:=q106 h4;have e5:a1.val=i.val*i2.val:=q140 h5;have e6:i3.val=x.val/2^64:=q106 h6;have e7:b0.val=i3.val*i1.val:=q140 h7;have e8:i4.val=c0.val/2^64:=q106 h8;have e9:i5.val=a1.val%2^64:=q137 i5 (q73 a1) h9;have e10:i6.val=i4.val+i5.val:=q142 h10;have e11:i7.val=b0.val%2^64:=q137 i7 (q73 b0) h11;have e12:c1.val=i6.val+i7.val:=q142 h12;have e13:i8.val=c1.val%2^64:=q137 i8 (q144 c1) h13;have e14:i9.val=c0.val%2^64:=q137 i9 (q144 c0) h14;have e15:c01.val=i8.val*2^64+i9.val:=q130 h15;have e16:i10.val=i3.val*i2.val:=q140 h16;have e17:i11.val=c1.val/2^64:=q106 h17;have e18:i12.val=i10.val+i11.val:=q142 h18;have e19:i13.val=a1.val/2^64:=q106 h19;have e20:i14.val=i12.val+i13.val:=q142 h20;have e21:i15.val=b0.val/2^64:=q106 h21;have e22:c11.val=i14.val+i15.val:=q142 h22;have ew:q148 w=c11.val*2^128+c01.val:=q137 w (q128 c11 c01) h;have hx:x.val < 2^128:=by scalar_tac
  have hy:y.val < 2^128:=by scalar_tac
  have hxb:x.val%2^64 < 2^64∧x.val/2^64 < 2^64:=by constructor <;> omega
  have hyb:y.val%2^64 < 2^64∧y.val/2^64 < 2^64:=by constructor <;> omega
  rw [ew];have hxy:x.val*y.val=c0.val+(a1.val+b0.val)*2^64+i10.val*2^128:=by
    have hx2:x.val=i.val+2^64*i3.val:=by rw [e1,e6];omega
    have hy2:y.val=i1.val+2^64*i2.val:=by rw [e2,e4];omega
    rw [hx2,hy2,e3,e5,e7,e16];ring
  rw [hxy];omega
def DB (L hi lo:ℕ) (ru:Bool) (v:ℕ):Prop:=if ru then L*(hi-lo) ≤ v*2^64∧(v=0∨(v-1)*2^64 < L*(hi-lo))
  else v*2^64 ≤ L*(hi-lo)∧L*(hi-lo) < (v+1)*2^64
def DA (L hi lo:ℕ) (ru:Bool) (v:ℕ):Prop:=0 < lo∧(if ru then L*(hi-lo)*2^64 ≤ v*(hi*lo)∧(v=0∨(v-1)*(hi*lo) < L*(hi-lo)*2^64) else v*(hi*lo) ≤ L*(hi-lo)*2^64∧L*(hi-lo)*2^64 < (v+1)*(hi*lo))
lemma q7 {n0 n1 d:U128} {ru:Bool}
    {r:core.result.Result U128 errors.ErrorCode}
    (h:math.bit_math.checked_mul_div_round_up_if n0 n1 d ru=ok r):∀v,r=.Ok v → 0 < d.val∧(if ru then n0.val*n1.val ≤ v.val*d.val∧(v.val=0∨(v.val-1)*d.val < n0.val*n1.val) else v.val*d.val ≤ n0.val*n1.val∧n0.val*n1.val < (v.val+1)*d.val):=by
  intro v hv;subst hv;unfold math.bit_math.checked_mul_div_round_up_if at h
  by_cases hd:d=0#u128
  · rw [if_pos hd] at h
    simp only [ok.injEq] at h
    injection h
  · rw [if_neg hd] at h
    obtain ⟨o,ho,hrest⟩:=q89 h;obtain ⟨r1,hr1,hrest2⟩:=q89 hrest;have hcm:=q26 ho;unfold core.option.Option.ok_or at hr1
    cases o with
    | none =>
      simp only [ok.injEq] at hr1;rw [← hr1] at hrest2;simp [branch,from_residual,core.convert.FromSame] at hrest2
    | some p =>
      simp only [ok.injEq] at hr1;rw [← hr1] at hrest2;simp only [branch,bind_ok] at hrest2;have h:=hrest2;have hp:p.val=n0.val*n1.val:=hcm.1 p rfl;obtain ⟨n,hn,h⟩:=q89 h;have hn':=q145 hn;have hdpos:0 < d.val:=by
        by_contra hcon
        apply hd
        apply UScalar.eq_of_val_eq
        simp [show d.val=0 by omega]
      refine ⟨hdpos,?_⟩
      by_cases hru:ru=true
      · subst hru
        simp only [if_true] at h ⊢;obtain ⟨i,hi,h⟩:=q89 h;have hi':=q139 hi
        by_cases hrem:i > 0#u128
        · rw [if_pos hrem] at h
          obtain ⟨n2,hn2,h⟩:=q89 h;simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;have hn2':n2.val=n.val+1:=by simpa using q142 hn2
          have hdivmod:=Nat.div_add_mod p.val d.val;have hmodlt:p.val%d.val < d.val:=Nat.mod_lt _ hdpos;rw [hn2',hn'.1,← hp];simp only [Nat.add_sub_cancel];have hmul:(p.val/d.val)*d.val+p.val%d.val=p.val:=by
            rw [Nat.mul_comm];exact hdivmod
          have hexp:(p.val/d.val+1)*d.val=(p.val/d.val)*d.val+d.val:=by ring
          have hrem':0 < p.val%d.val:=by
            have hgt:(0#u128).val < i.val:=hrem;simp at hgt;omega
          refine ⟨?_,Or.inr ?_⟩ <;> nlinarith [hmul,hexp,hmodlt,hrem',hdpos]
        · rw [if_neg hrem] at h
          simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;have hrem0:p.val%d.val=0:=by
            have:¬(0 < i.val):=by
              intro hcon;apply hrem;exact hcon
            omega
          have hdivmod:=Nat.div_add_mod p.val d.val;have hmul:(p.val/d.val)*d.val=p.val:=by
            rw [Nat.mul_comm];omega
          rw [hn'.1,← hp]
          refine ⟨by nlinarith [hmul],?_⟩
          by_cases hv0:p.val/d.val=0
          · exact Or.inl hv0
          · refine Or.inr ?_
            have h1:(p.val/d.val-1)*d.val=(p.val/d.val)*d.val-d.val:=by
              rw [Nat.sub_mul,Nat.one_mul]
            have hle:d.val ≤ (p.val/d.val)*d.val:=Nat.le_mul_of_pos_left d.val (by omega)
            omega
      · have hruf:ru=false:=by cases ru with | false=>rfl | true=>exact absurd rfl hru
        subst hruf;simp only [reduceCtorEq,if_false] at h ⊢;simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;have hdivmod:=Nat.div_add_mod p.val d.val;have hmodlt:p.val%d.val < d.val:=Nat.mod_lt _ hdpos;have hmul:(p.val/d.val)*d.val+p.val%d.val=p.val:=by
          rw [Nat.mul_comm];exact hdivmod
        have hexp:(p.val/d.val+1)*d.val=(p.val/d.val)*d.val+d.val:=by ring
        rw [hn'.1,← hp]
        constructor <;> omega
lemma q21 {n d:U128} {ru:Bool}
    {r:core.result.Result U128 errors.ErrorCode}
    (h:math.bit_math.div_round_up_if n d ru=ok r):∀v,r=.Ok v → 0 < d.val∧(if ru then n.val ≤ v.val*d.val∧(v.val=0∨(v.val-1)*d.val < n.val) else v.val*d.val ≤ n.val∧n.val < (v.val+1)*d.val):=by
  unfold math.bit_math.div_round_up_if at h
  by_cases hd:d=0#u128
  · rw [if_pos hd] at h
    simp only [ok.injEq] at h;intro v hv;rw [← h] at hv;injection hv
  · rw [if_neg hd] at h
    obtain ⟨q,hq,h⟩:=q89 h;have hq':=q145 hq;have hdpos:0 < d.val:=by omega
    intro v hv
    refine ⟨by omega,?_⟩
    by_cases hru:ru=true
    · subst hru
      simp only [if_true] at h ⊢;obtain ⟨i,hi,h⟩:=q89 h;have hi':=q139 hi
      by_cases hrem:i > 0#u128
      · rw [if_pos hrem] at h
        obtain ⟨q1,hq1,h⟩:=q89 h;simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h
        injection hv with hv1
        subst hv1;have hq1':q1.val=q.val+1:=by simpa using q142 hq1
        have hdivmod:=Nat.div_add_mod n.val d.val;have hmodlt:n.val%d.val < d.val:=Nat.mod_lt _ (by omega)
        rw [hq1',hq'.1];simp only [Nat.add_sub_cancel];have hmul:(n.val/d.val)*d.val+n.val%d.val=n.val:=by
          rw [Nat.mul_comm];exact hdivmod
        have hexp:(n.val/d.val+1)*d.val=(n.val/d.val)*d.val+d.val:=by ring
        have hrem':0 < n.val%d.val:=by
          have hgt:(0#u128).val < i.val:=hrem;simp at hgt;omega
        refine ⟨?_,Or.inr ?_⟩ <;> nlinarith [hmul,hexp,hmodlt,hrem',hdpos]
      · rw [if_neg hrem] at h
        simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h
        injection hv with hv1
        subst hv1;have hrem0:n.val%d.val=0:=by
          have:¬(0 < i.val):=fun hcon=>hrem hcon;omega
        have hdivmod:=Nat.div_add_mod n.val d.val;have hmul:(n.val/d.val)*d.val=n.val:=by
          rw [Nat.mul_comm];omega
        rw [hq'.1]
        refine ⟨by nlinarith [hmul],?_⟩
        by_cases hv0:n.val/d.val=0
        · exact Or.inl hv0
        · refine Or.inr ?_
          have h1:(n.val/d.val-1)*d.val=(n.val/d.val)*d.val-d.val:=by
            rw [Nat.sub_mul,Nat.one_mul]
          have hle:d.val ≤ (n.val/d.val)*d.val:=Nat.le_mul_of_pos_left d.val (by omega)
          omega
    · have hruf:ru=false:=by cases ru with | false=>rfl | true=>exact absurd rfl hru
      subst hruf;simp only [reduceCtorEq,if_false] at h ⊢;simp only [ok.injEq] at h;rw [← h] at hv
      injection hv with hv1
      subst hv1;have hdivmod:=Nat.div_add_mod n.val d.val;have hmodlt:n.val%d.val < d.val:=Nat.mod_lt _ (by omega)
      have hmul:(n.val/d.val)*d.val+n.val%d.val=n.val:=by
        rw [Nat.mul_comm];exact hdivmod
      have hexp:(n.val/d.val+1)*d.val=(n.val/d.val)*d.val+d.val:=by ring
      rw [hq'.1]
      constructor <;> omega
lemma q66 {p0 p1 lo hi:U128} (h:math.token_math.increasing_price_order p0 p1=ok (lo,hi)):lo.val=min p0.val p1.val∧hi.val=max p0.val p1.val:=by
  unfold math.token_math.increasing_price_order at h
  by_cases hgt:p0 > p1
  · rw [if_pos hgt] at h
    simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;have:p1.val < p0.val:=hgt
    constructor <;> omega
  · rw [if_neg hgt] at h
    simp only [ok.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;have:¬(p1.val < p0.val):=fun hcon=>hgt hcon
    constructor <;> omega
lemma q71 {T E:Type} {o:Option T} {e:E} {x:T} (h:core.option.Option.ok_or o e=ok (.Ok x)):∃v,o=some v∧v=x:=by
  cases o with
  | none=>simp [core.option.Option.ok_or] at h
  | some v =>
    simp only [core.option.Option.ok_or,ok.injEq,core.result.Result.Ok.injEq] at h;exact ⟨v,rfl,h⟩
lemma q50 {p0 p1 L:U128} {ru:Bool}
    {r:core.result.Result Amt errors.ErrorCode}
    (h:math.token_math.try_get_amount_delta_b p0 p1 L ru=ok r):match r with
    | .Ok (.Valid v)=>DB L.val (max p0.val p1.val) (min p0.val p1.val) ru v.val
    | .Ok (.ExceedsMax _) =>
        (2^64-1)*2^64 < L.val*(max p0.val p1.val-min p0.val p1.val)
    | .Err _=>True:=by
  unfold math.token_math.try_get_amount_delta_b at h;obtain ⟨⟨lo,hi⟩,hlohi,h⟩:=q89 h;have hlohi':=q66 hlohi;obtain ⟨n1,hn1,h⟩:=q89 h;have hdiff:n1.val=max p0.val p1.val-min p0.val p1.val:=by
    have:=q146 hn1;omega
  by_cases hL:L=0#u128
  · rw [if_pos hL] at h
    simp only [ok.injEq] at h;subst h;have hLv:L.val=0:=by rw [hL];rfl
    cases ru <;> simp [DB,hLv]
  · rw [if_neg hL] at h
    by_cases hn10:n1=0#u128
    · rw [if_pos hn10] at h
      simp only [ok.injEq] at h;subst h;have hd0:max p0.val p1.val-min p0.val p1.val=0:=by
        have:n1.val=0:=by rw [hn10];rfl
        omega
      cases ru <;> simp [DB,hd0]
    · rw [if_neg hn10] at h
      obtain ⟨o,ho,h⟩:=q89 h;have hcm:=q26 ho
      cases o with
      | none =>
        simp only [ok.injEq] at h;subst h;have hge:=hcm.2 rfl;rw [hdiff] at hge;have hlt:(2^64-1)*2^64 < 2^128:=by norm_num
        omega
      | some p =>
        have hp:p.val=L.val*(max p0.val p1.val-min p0.val p1.val):=by
          rw [hcm.1 p rfl,hdiff]
        obtain ⟨i,hi,h⟩:=q89 h;obtain ⟨result,hresult,h⟩:=q89 h;obtain ⟨sr,hsr,h⟩:=q89 h;simp only [math.bit_math.Q64_RESOLUTION] at hi;have hi':=q124 hi;have hresult':=q105 hresult;have hp128:p.val < 2^128:=by scalar_tac
        have hidiv:i.val=p.val/2^64:=by
          rw [hi'];simp [Nat.shiftRight_eq_div_pow]
        have hi64:i.val < 2^64:=by omega
        have hres:result.val=p.val/2^64:=by omega
        have hsr':(sr=true → ru=true∧0 < p.val%2^64)∧(sr=false → ru=false∨p.val%2^64=0):=by
          cases ru with
          | false =>
            simp only [reduceCtorEq,if_false,ok.injEq] at hsr;subst hsr
            constructor <;> intro hcon
            · simp at hcon
            · exact Or.inl rfl
          | true =>
            simp only [if_true] at hsr;obtain ⟨i1,hi1,hsr⟩:=q89 hsr;have hi1':=q118 hi1;simp only [math.bit_math.Q64_MASK] at hi1';have hmask:(18446744073709551615#u128).val=2^64-1:=rfl;rw [hmask,q93] at hi1';simp only [ok.injEq] at hsr;subst hsr
            constructor <;> intro hcon
            · refine ⟨rfl,?_⟩
              have hcon':i1 > 0#u128:=by simpa using hcon
              have:(0#u128).val < i1.val:=hcon';simp at this;omega
            · right
              by_contra hne
              have hgt:i1 > 0#u128:=by
                show (0#u128).val < i1.val;simp;omega
              simp [hgt] at hcon
        have hdivmod:=Nat.div_add_mod p.val (2^64);have hmodlt:p.val%2^64 < 2^64:=Nat.mod_lt _ (by norm_num)
        by_cases hsrt:sr=true
        · rw [if_pos hsrt] at h
          by_cases hmax:result=core.num.U64.MAX
          · rw [if_pos hmax] at h
            simp only [ok.injEq] at h;subst h;have hresmax:result.val=2^64-1:=by
              rw [hmax];rfl
            have hrem:=(hsr'.1 hsrt).2;omega
          · rw [if_neg hmax] at h
            rw [if_pos hsrt] at h;obtain ⟨result1,hresult1,h⟩:=q89 h;simp only [ok.injEq] at h;subst h;have hresult1':result1.val=result.val+1:=by
              simpa using q142 hresult1
            have hru:=(hsr'.1 hsrt).1;subst hru;have hrem:=(hsr'.1 hsrt).2;simp only [DB,if_true]
            constructor <;> omega
        · have hsrf:sr=false:=by cases sr with | false=>rfl | true=>exact absurd rfl hsrt
          rw [if_neg hsrt,if_neg hsrt] at h;simp only [ok.injEq] at h;subst h;have hcase:=hsr'.2 hsrf
          cases ru with
          | true =>
            have hrem:p.val%2^64=0:=by
              cases hcase with
              | inl hcon=>simp at hcon
              | inr hcon=>exact hcon
            simp only [DB,if_true]
            constructor <;> omega
          | false =>
            simp only [DB,if_false]
            constructor <;> omega
lemma q46 {p0 p1 L:U128} {ru:Bool}
    {r:core.result.Result U64 errors.ErrorCode}
    (h:math.token_math.get_amount_delta_b p0 p1 L ru=ok r):∀v,r=.Ok v → DB L.val (max p0.val p1.val) (min p0.val p1.val) ru v.val:=by
  intro v hv;subst hv;unfold math.token_math.get_amount_delta_b at h;obtain ⟨r1,hr1,h⟩:=q89 h;have hspec:=q50 hr1
  cases r1 with
  | Ok adu =>
    cases adu with
    | Valid v' =>
      simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;exact hspec
    | ExceedsMax e =>
      simp only [ok.injEq] at h
      injection h
  | Err e =>
    simp only [ok.injEq] at h
    injection h
lemma q116 {P L:U128} {amt:U64} {input:Bool}
    {r:core.result.Result U128 errors.ErrorCode}
    (h:math.token_math.get_next_sqrt_price_from_b_round_down P L amt input=ok r):∀N,r=.Ok N → 0 < L.val∧(if input then P.val ≤ N.val∧L.val*(N.val-P.val) ≤ amt.val*2^64∧amt.val*2^64 < L.val*(N.val-P.val)+L.val else N.val ≤ P.val∧amt.val*2^64 ≤ L.val*(P.val-N.val)∧(P.val-N.val=0∨(P.val-N.val-1)*L.val < amt.val*2^64)):=by
  intro N hv;subst hv;unfold math.token_math.get_next_sqrt_price_from_b_round_down at h;obtain ⟨i,hi,h⟩:=q89 h;obtain ⟨ax,hax,h⟩:=q89 h;have hi':i.val=amt.val:=q108 hi;simp only [math.bit_math.Q64_RESOLUTION] at hax;have hax':=q114 hax;have hamt:amt.val < 2^64:=by scalar_tac
  have haxv:ax.val=amt.val*2^64:=by
    have h1:ax.val=(amt.val*2^64)%2^128:=by
      rw [hax'.1,hi'];norm_num
    rw [h1,Nat.mod_eq_of_lt (by nlinarith [hamt])]
  obtain ⟨r,hr,hrest⟩:=q89 h;obtain ⟨cf,hcf,hrest2⟩:=q89 hrest;obtain ⟨q,hq,h⟩:∃q,math.bit_math.div_round_up_if ax L (!input)=ok (.Ok q)∧(if input=true then
        lift (U128.checked_add P q) >>= fun o=>core.option.Option.ok_or o errors.ErrorCode.SqrtPriceOutOfBounds
        else lift (U128.checked_sub P q) >>= fun o=>core.option.Option.ok_or o errors.ErrorCode.SqrtPriceOutOfBounds)=ok (.Ok N):=by
    cases r with
    | Ok q =>
      simp [branch] at hcf
      rw [← hcf] at hrest2;exact ⟨q,hr,hrest2⟩
    | Err e =>
      simp [branch] at hcf
      rw [← hcf] at hrest2;simp [from_residual,core.convert.FromSame] at hrest2
  have hqspec:=q21 hq q rfl;rw [haxv] at hqspec
  refine ⟨hqspec.1,?_⟩
  cases input with
  | true =>
    simp only [Bool.not_true,reduceCtorEq,if_false] at hqspec;simp only [if_true] at h ⊢;obtain ⟨o,ho,h⟩:=q89 h;obtain ⟨N',ho',rfl⟩:=q71 h;have hN:=(q30 ho).1 N' ho'
    refine ⟨by omega,?_,?_⟩
    · have:N'.val-P.val=q.val:=by omega
      rw [this,Nat.mul_comm];exact hqspec.2.1
    · have:N'.val-P.val=q.val:=by omega
      rw [this];have h2:=hqspec.2.2;nlinarith [hqspec.1]
  | false =>
    simp only [Bool.not_false,if_true] at hqspec;simp only [reduceCtorEq,if_false] at h ⊢;obtain ⟨o,ho,h⟩:=q89 h;obtain ⟨N',ho',rfl⟩:=q71 h;have hN:=(q28 ho).1 N' ho'
    refine ⟨by omega,?_,?_⟩
    · have:P.val-N'.val=q.val:=by omega
      rw [this,Nat.mul_comm L.val q.val];exact hqspec.2.1
    · have:P.val-N'.val=q.val:=by omega
      rw [this];exact hqspec.2.2
theorem q69 (x:U128):U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x
     ⦃z=>z.val=x.val/2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128;simp only [math.u256_math.U64_RESOLUTION];have h:=U128.ShiftRight_spec x 64#u32 (by decide)
  refine Aeneas.Std.WP.spec_mono h ?_
  intro z hz;rw [hz.1];simp [Nat.shiftRight_eq_div_pow]
theorem q39 (r:core.ops.range.Range Usize):core.iter.range.IteratorRange.next core.iter.range.StepUsize r
     ⦃p=>if r.start.val < r.end.val then
          p.1=some r.start∧p.2.start.val=r.start.val+1∧p.2.end=r.end
        else p.1=none∧p.2=r⦄:=by
  have h:=core.iter.range.IteratorRange.next_UScalar_spec
    (cloneInst:=core.clone.CloneUsize)
    (partialOrdInst:=core.cmp.PartialOrdUsize)
    (by intro x;rfl)
    (by intro a b;rfl) r
  refine Aeneas.Std.WP.spec_mono h ?_
  rintro ⟨opt,range'⟩ ⟨h1,h2⟩
  simp only []
  by_cases hlt:r.start.val < r.end.val
  · rw [if_pos hlt] at h1 ⊢
    exact ⟨h1.1,h1.2,h2⟩
  · rw [if_neg hlt] at h1 ⊢
    obtain ⟨ho,hs⟩:=h1
    refine ⟨ho,?_⟩
    cases r;cases range'
    simp at hs h2 ⊢
    exact ⟨hs,h2⟩
lemma q119 (w:U256) (k:ℕ) (hk:k < 4):q148 w/2^(64*k)=word w k+2^64*(q148 w/2^(64*(k+1))):=by
  have h1:=q41 w k hk;have h2:=Nat.mod_add_div (q148 w/2^(64*k)) (2^64);have hpow:(2:ℕ)^(64*(k+1))=2^(64*k)*2^64:=by
    rw [show 64*(k+1)=64*k+64 by ring,pow_add]
  have h3:(q148 w/2^(64*k))/2^64=q148 w/2^(64*(k+1)):=by
    rw [Nat.div_div_eq_div_mul,← hpow]
  calc q148 w/2^(64*k)=(q148 w/2^(64*k))%2^64+2^64*((q148 w/2^(64*k))/2^64):=(Nat.mod_add_div _ _).symm
    _=word w k+2^64*(q148 w/2^(64*(k+1))):=by rw [← h1,h3]
lemma q75 (w:U256) (k:ℕ) (hk:k ≤ 4) (hz:∀i,k ≤ i → i < 4 → word w i=0):q148 w=q148 w%2^(64*k):=by
  have hz0:=hz 0;have hz1:=hz 1;have hz2:=hz 2;have hz3:=hz 3;have h0:=q135 w 0 (by norm_num)
  have h1:=q135 w 1 (by norm_num)
  have h2:=q135 w 2 (by norm_num)
  have h3:=q135 w 3 (by norm_num)
  interval_cases k <;> simp only [q125] <;> norm_num <;> omega
lemma q48 (M Q A B A2 B2 R wa wb c i cr:ℕ) (hinv:R+c*M+(wa+Q*A2+(wb+Q*B2))*M=A+B) (htM:(i+cr*Q)*M=(wa+wb+c)*M):(R+i*M)+cr*(M*Q)+(A2+B2)*(M*Q)=A+B:=by
  ring_nf at hinv htM ⊢
  omega
lemma q76 (k:ℕ):(2:ℕ)^(64*(k+1))=2^(64*k)*2^64:=by
  rw [show 64*(k+1)=64*k+64 by ring,pow_add]
lemma q97 {R i k:ℕ} (hR:R < 2^(64*k)) (hi:i < 2^64):(R+i*2^(64*k))%2^(64*(k+1))=R+i*2^(64*k):=by
  apply Nat.mod_eq_of_lt
  calc R+i*2^(64*k) < 2^(64*k)+i*2^(64*k):=Nat.add_lt_add_right hR _
    _=(i+1)*2^(64*k):=by ring
    _ ≤ 2^64*2^(64*k):=Nat.mul_le_mul_right _ hi
    _=2^(64*(k+1)):=by rw [q76,Nat.mul_comm]
lemma q55 {R1 R i c1 Da Db A B k:ℕ} (hR1:R1=R+i*2^(64*k)) (hmod0:(R+i*2^(64*k))%2^(64*(k+1))=R+i*2^(64*k)) (key:(R+i*2^(64*k))+c1*2^(64*(k+1))+(Da+Db)*2^(64*(k+1))=A+B):R1%2^(64*(k+1))+c1*2^(64*(k+1))+(Da+Db)*2^(64*(k+1))=A+B:=by
  rw [hR1,hmod0];exact key
theorem q62 (a b:U256) (iter:core.ops.range.Range Usize) (result:U256) (carry:U128) (hk:iter.start.val ≤ 4) (hend:iter.end.val=4) (hc:carry.val ≤ 1) (hinv:q148 result%2^(64*iter.start.val)+carry.val*2^(64*iter.start.val)+(q148 a/2^(64*iter.start.val)+q148 b/2^(64*iter.start.val))*2^(64*iter.start.val)=q148 a+q148 b) (hz:∀i,iter.start.val ≤ i → i < 4 → word result i=0):math.u256_math.U256Muldiv.add_loop iter a b result carry
     ⦃w=>q148 w=q148 a+q148 b∨q148 w+2^256=q148 a+q148 b⦄:=by
  unfold math.u256_math.U256Muldiv.add_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.ops.range.Range Usize × U256 × U128=>4-s.1.start.val)
    (inv:=fun s:core.ops.range.Range Usize × U256 × U128=>s.1.start.val ≤ 4∧s.1.end.val=4∧s.2.2.val ≤ 1∧q148 s.2.1%2^(64*s.1.start.val)+s.2.2.val*2^(64*s.1.start.val)+(q148 a/2^(64*s.1.start.val)+q148 b/2^(64*s.1.start.val))*2^(64*s.1.start.val)=q148 a+q148 b∧∀i,s.1.start.val ≤ i → i < 4 → word s.2.1 i=0)
    (post:=fun w:U256=>q148 w=q148 a+q148 b∨q148 w+2^256=q148 a+q148 b)
    (body:=fun s=>math.u256_math.U256Muldiv.add_loop.body a b s.1 s.2.1 s.2.2)
    (x:=(iter,result,carry))
  · intro s hs
    obtain ⟨hk,hend,hc,hinv,hz⟩:=hs;unfold math.u256_math.U256Muldiv.add_loop.body
    apply Aeneas.Std.WP.spec_bind (q39 s.1)
    intro ⟨o,iter1⟩ ho
    by_cases hk4:s.1.start.val < 4
    · rw [if_pos (hend ▸ hk4:s.1.start.val < s.1.end.val)] at ho
      obtain ⟨rfl,hstart,hend1⟩:=ho;change iter1.start.val=s.1.start.val+1 at hstart;change iter1.end=s.1.end at hend1
      apply Aeneas.Std.WP.spec_bind (q22 a s.1.start hk4)
      intro x hx
      apply Aeneas.Std.WP.spec_bind (q22 b s.1.start hk4)
      intro y hy;have hx64:x.val < 2^64:=by rw [hx];exact q135 a _ hk4
      have hy64:y.val < 2^64:=by rw [hy];exact q135 b _ hk4
      apply Aeneas.Std.WP.spec_bind (U128.add_spec (x:=x) (y:=y) (by
        rw [U128.max_eq];clear*- hx64 hy64;omega))
      intro i1 hi1
      apply Aeneas.Std.WP.spec_bind (U128.add_spec (x:=i1) (y:=s.2.2) (by
        rw [U128.max_eq];clear*- hi1 hx64 hy64 hc;omega))
      intro t ht
      apply Aeneas.Std.WP.spec_bind (q144 t)
      intro i2 hi2
      apply Aeneas.Std.WP.spec_bind (q32 s.2.1 s.1.start i2 hk4)
      intro result1 hresult1
      apply Aeneas.Std.WP.spec_bind (q69 t)
      intro carry1 hcarry1;simp only [WP.spec_ok];have htval:t.val=word a s.1.start.val+word b s.1.start.val +
          s.2.2.val:=by rw [ht,hi1,hx,hy,add_assoc]
      have hcarry_le:carry1.val ≤ 1:=by
        have hwa:word a s.1.start.val < 2^64:=hx ▸ hx64;have hwb:word b s.1.start.val < 2^64:=hy ▸ hy64;have htlt:t.val < 2*2^64:=by
          rw [htval];clear*- hwa hwb hc;omega
        rw [hcarry1];exact Nat.le_of_lt_succ
          ((Nat.div_lt_iff_lt_mul (pow_pos Nat.zero_lt_two 64)).mpr htlt)
      refine ⟨⟨by rw [hstart];exact hk4,by rw [hend1];exact hend,hcarry_le,?_,?_⟩,by rw [hstart];clear*- hk4;omega⟩
      · have hpow:(2:ℕ)^(64*(s.1.start.val+1))=2^(64*s.1.start.val)*2^64:=q76 _
        have hlow:=q75 s.2.1 s.1.start.val (Nat.le_of_lt hk4) hz;have hzk:word s.2.1 s.1.start.val=0:=hz s.1.start.val le_rfl hk4;have hvaleq:q148 result1=q148 s.2.1+i2.val*2^(64*s.1.start.val):=by
          have h:=hresult1.1;rw [hzk,Nat.zero_mul,Nat.add_zero] at h;exact h
        have hlt1:q148 s.2.1 < 2^(64*s.1.start.val):=by
          have h:q148 s.2.1%2^(64*s.1.start.val) < 2^(64*s.1.start.val):=Nat.mod_lt _ (pow_pos Nat.zero_lt_two (64*s.1.start.val));exact hlow.symm ▸ h
        have hi2lt:i2.val < 2^64:=i2.bv.isLt;have hmod0:(q148 s.2.1+i2.val*2^(64*s.1.start.val))
           %2^(64*(s.1.start.val+1))=q148 s.2.1+i2.val*2^(64*s.1.start.val):=q97 hlt1 hi2lt
        have key:(q148 s.2.1+i2.val*2^(64*s.1.start.val))+carry1.val*2^(64*(s.1.start.val+1))+(q148 a/2^(64*(s.1.start.val+1))+q148 b/2^(64*(s.1.start.val+1)))*2^(64*(s.1.start.val+1))=q148 a+q148 b:=by
          rw [← hlow] at hinv;have ha:=q119 a s.1.start.val hk4;have hb:=q119 b s.1.start.val hk4;rw [ha,hb] at hinv;have ht2:i2.val+carry1.val*2^64=t.val:=by
            have h:=Nat.mod_add_div t.val (2^64);rw [← hi2,← hcarry1,Nat.mul_comm (2^64) carry1.val] at h;exact h
          have htM:(i2.val+carry1.val*2^64)*2^(64*s.1.start.val)=(word a s.1.start.val+word b s.1.start.val+s.2.2.val)*2^(64*s.1.start.val):=by
            rw [ht2,htval]
          rw [hpow] at hinv ⊢;exact q48 (2^(64*s.1.start.val)) (2^64) (q148 a) (q148 b) (q148 a/(2^(64*s.1.start.val)*2^64)) (q148 b/(2^(64*s.1.start.val)*2^64)) (q148 s.2.1) (word a s.1.start.val) (word b s.1.start.val)
            s.2.2.val i2.val carry1.val hinv htM
        rw [hstart];exact q55 hvaleq hmod0 key
      · intro i hi hi4
        obtain ⟨-,hwords,-⟩:=hresult1;rw [hwords i hi4 (by
          rw [hstart] at hi;exact (Nat.ne_of_lt hi).symm)]
        exact hz i (by
          rw [hstart] at hi;exact Nat.le_of_succ_le hi) hi4
    · rw [if_neg (by rw [hend];exact hk4:¬s.1.start.val < s.1.end.val)] at ho
      obtain ⟨rfl,-⟩:=ho;change Aeneas.Std.WP.spec (ok (ControlFlow.done s.2.1)) _;rw [Aeneas.Std.WP.spec_ok];have hk':s.1.start.val=4:=Nat.le_antisymm hk (Nat.le_of_not_lt hk4);rw [hk'] at hinv;have ha:=q117 a;have hb:=q117 b;have hr:=q117 s.2.1;rw [show 64*4=256 from rfl,Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb] at hinv
      by_cases hc0:s.2.2.val=0
      · left
        clear*- hinv hc0;omega
      · right
        have hc1:s.2.2.val=1:=by
          clear*- hc hc0;omega
        clear*- hinv hc1;omega
  · exact ⟨hk,hend,hc,hinv,hz⟩
lemma q151 {a b w:U256} (h:math.u256_math.U256Muldiv.add a b=ok w):q148 w=q148 a+q148 b∨q148 w+2^256=q148 a+q148 b:=by
  unfold math.u256_math.U256Muldiv.add at h;obtain ⟨result,hresult,h⟩:=q89 h;have hr:q148 result=0:=by
    have:=q137 result (q128 0#u128 0#u128) hresult;simpa using this
  have hwords:∀i,i < 4 → word result i=0:=by
    intro i hi;have h0:=q135 result 0 (by norm_num)
    have h1:=q135 result 1 (by norm_num)
    have h2:=q135 result 2 (by norm_num)
    have h3:=q135 result 3 (by norm_num)
    rw [q125] at hr
    interval_cases i <;> omega
  simp only [math.u256_math.NUM_WORDS] at h;exact q137 w (q62 a b _ result 0#u128 (by decide) (by decide) (by decide) (by simp [hr]) (fun i _ hi=>hwords i hi)) h
lemma q38 (w:U256) (k:ℕ) (hk:k < 4):q148 w%2^(64*(k+1))=q148 w%2^(64*k)+word w k*2^(64*k):=by
  have h0:=q135 w 0 (by norm_num)
  have h1:=q135 w 1 (by norm_num)
  have h2:=q135 w 2 (by norm_num)
  have h3:=q135 w 3 (by norm_num)
  interval_cases k <;> simp only [q125] <;> norm_num <;> omega
lemma q33 {R Bm Am wa wb c t1 c1 M Q:ℕ} (hinv:R+Bm=Am+c*M) (htM:(t1+wb+c)*M=(wa+c1*Q)*M):(R+t1*M)+(Bm+wb*M)=(Am+wa*M)+c1*(M*Q):=by
  ring_nf at hinv htM ⊢
  omega
lemma q79 {R1 R t1 Bv Bm wb Av Am wa c1 k:ℕ} (hR1:R1=R+t1*2^(64*k)) (hmod0:(R+t1*2^(64*k))%2^(64*(k+1))=R+t1*2^(64*k)) (hBmod:Bv%2^(64*(k+1))=Bm+wb*2^(64*k)) (hAmod:Av%2^(64*(k+1))=Am+wa*2^(64*k)) (key:(R+t1*2^(64*k))+(Bm+wb*2^(64*k))=(Am+wa*2^(64*k))+c1*(2^(64*k)*2^64)):R1%2^(64*(k+1))+Bv%2^(64*(k+1))=Av%2^(64*(k+1))+c1*2^(64*(k+1)):=by
  rw [hR1,hmod0,hBmod,hAmod,q76];exact key
theorem q63 (a b:U256) (iter:core.ops.range.Range Usize) (result:U256) (carry:U64) (hk:iter.start.val ≤ 4) (hend:iter.end.val=4) (hc:carry.val ≤ 1) (hinv:q148 result%2^(64*iter.start.val)+q148 b%2^(64*iter.start.val)=q148 a%2^(64*iter.start.val)+carry.val*2^(64*iter.start.val)) (hz:∀i,iter.start.val ≤ i → i < 4 → word result i=0):math.u256_math.U256Muldiv.sub_loop iter a b result carry
     ⦃w=>q148 w+q148 b=q148 a∨q148 w+q148 b=q148 a+2^256⦄:=by
  unfold math.u256_math.U256Muldiv.sub_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.ops.range.Range Usize × U256 × U64=>4-s.1.start.val)
    (inv:=fun s:core.ops.range.Range Usize × U256 × U64=>s.1.start.val ≤ 4∧s.1.end.val=4∧s.2.2.val ≤ 1∧q148 s.2.1%2^(64*s.1.start.val)+q148 b%2^(64*s.1.start.val)=q148 a%2^(64*s.1.start.val)+s.2.2.val*2^(64*s.1.start.val)∧∀i,s.1.start.val ≤ i → i < 4 → word s.2.1 i=0)
    (post:=fun w:U256=>q148 w+q148 b=q148 a∨q148 w+q148 b=q148 a+2^256)
    (body:=fun s=>math.u256_math.U256Muldiv.sub_loop.body a b s.1 s.2.1 s.2.2)
    (x:=(iter,result,carry))
  · intro s hs
    obtain ⟨hk,hend,hc,hinv,hz⟩:=hs;unfold math.u256_math.U256Muldiv.sub_loop.body
    apply Aeneas.Std.WP.spec_bind (q39 s.1)
    intro ⟨o,iter1⟩ ho
    by_cases hk4:s.1.start.val < 4
    · rw [if_pos (hend ▸ hk4:s.1.start.val < s.1.end.val)] at ho
      obtain ⟨rfl,hstart,hend1⟩:=ho;change iter1.start.val=s.1.start.val+1 at hstart;change iter1.end=s.1.end at hend1
      apply Aeneas.Std.WP.spec_bind (q67 a s.1.start hk4)
      intro x hx
      apply Aeneas.Std.WP.spec_bind (q67 b s.1.start hk4)
      intro y hy;have hstep_over:(lift (core.num.U64.overflowing_sub x y):Result (U64 × Bool))⦃p=>(if x.val < y.val then p.1.val+y.val=x.val+2^64∧p.2=true else p.1.val=x.val-y.val∧p.2=false)⦄:=by
        simp only [lift,WP.spec_ok];have h:=core.num.U64.overflowing_sub_eq x y;simpa [U64.size,U64.numBits] using h
      apply Aeneas.Std.WP.spec_bind hstep_over
      intro ⟨t0,ov0⟩ ht0;have hstep_over1:(lift (core.num.U64.overflowing_sub t0 s.2.2):Result (U64 × Bool))⦃p=>(if t0.val < s.2.2.val then
            p.1.val+s.2.2.val=t0.val+2^64∧p.2=true
           else p.1.val=t0.val-s.2.2.val∧p.2=false)⦄:=by
        simp only [lift,WP.spec_ok];have h:=core.num.U64.overflowing_sub_eq t0 s.2.2;simpa [U64.size,U64.numBits] using h
      apply Aeneas.Std.WP.spec_bind hstep_over1
      intro ⟨t1,ov1⟩ ht1
      apply Aeneas.Std.WP.spec_bind (q32 s.2.1 s.1.start t1 hk4)
      intro result1 hresult1;have hzk:word s.2.1 s.1.start.val=0:=hz s.1.start.val le_rfl hk4;have hvaleq:q148 result1=q148 s.2.1+t1.val*2^(64*s.1.start.val):=by
        have h:=hresult1.1;rw [hzk,Nat.zero_mul,Nat.add_zero] at h;exact h
      have hlow:=q75 s.2.1 s.1.start.val (Nat.le_of_lt hk4) hz;have hlt1:q148 s.2.1 < 2^(64*s.1.start.val):=by
        have h:q148 s.2.1%2^(64*s.1.start.val) < 2^(64*s.1.start.val):=Nat.mod_lt _ (pow_pos Nat.zero_lt_two (64*s.1.start.val));exact hlow.symm ▸ h
      have ht1lt:t1.val < 2^64:=t1.bv.isLt;have hmod0:(q148 s.2.1+t1.val*2^(64*s.1.start.val))
         %2^(64*(s.1.start.val+1))=q148 s.2.1+t1.val*2^(64*s.1.start.val):=q97 hlt1 ht1lt
      have hAmod:=q38 a s.1.start.val hk4;have hBmod:=q38 b s.1.start.val hk4;have hinv':q148 s.2.1+q148 b%2^(64*s.1.start.val)=q148 a%2^(64*s.1.start.val)+s.2.2.val*2^(64*s.1.start.val):=by omega
      have hxlt:x.val < 2^64:=hx ▸ q135 a _ hk4;have hylt:y.val < 2^64:=hy ▸ q135 b _ hk4;have ht0lt:t0.val < 2^64:=t0.bv.isLt
      by_cases hov0:ov0=true
      · have ht:t1.val+word b s.1.start.val+s.2.2.val=word a s.1.start.val+1*2^64:=by
          by_cases hxy:x.val < y.val
          · have e0:t0.val+y.val=x.val+2^64:=by
              have h:=ht0;rw [if_pos hxy] at h;exact h.1
            by_cases h2:t0.val < s.2.2.val
            · have e1:t1.val+s.2.2.val=t0.val+2^64:=by
                have h:=ht1;rw [if_pos h2] at h;exact h.1
              omega
            · have e1:t1.val=t0.val-s.2.2.val:=by
                have h:=ht1;rw [if_neg h2] at h;exact h.1
              omega
          · have hov:ov0=false:=by
              have h:=ht0;rw [if_neg hxy] at h;exact h.2
            rw [hov] at hov0;exact absurd hov0 (by decide)
        rw [if_pos hov0];simp only [WP.spec_ok]
        refine ⟨⟨by rw [hstart];exact hk4,by rw [hend1];exact hend,
          by decide,?_,?_⟩,by rw [hstart];clear*- hk4;omega⟩
        · have htM:(t1.val+word b s.1.start.val+s.2.2.val)*2^(64*s.1.start.val)=(word a s.1.start.val+1*2^64)*2^(64*s.1.start.val):=by
            rw [ht]
          have key:=q33 hinv' htM;rw [hstart];exact q79 hvaleq hmod0 hBmod hAmod key
        · intro i hi hi4
          obtain ⟨-,hwords,-⟩:=hresult1;rw [hwords i hi4 (by rw [hstart] at hi;exact (Nat.ne_of_lt hi).symm)]
          exact hz i (by rw [hstart] at hi;exact Nat.le_of_succ_le hi) hi4
      · by_cases hov1:ov1=true
        · have ht:t1.val+word b s.1.start.val+s.2.2.val=word a s.1.start.val+1*2^64:=by
            by_cases hxy:x.val < y.val
            · have hov:ov0=true:=by
                have h:=ht0;rw [if_pos hxy] at h;exact h.2
              exact absurd hov hov0
            · have e0:t0.val=x.val-y.val:=by
                have h:=ht0;rw [if_neg hxy] at h;exact h.1
              by_cases h2:t0.val < s.2.2.val
              · have e1:t1.val+s.2.2.val=t0.val+2^64:=by
                  have h:=ht1;rw [if_pos h2] at h;exact h.1
                omega
              · have hov:ov1=false:=by
                  have h:=ht1;rw [if_neg h2] at h;exact h.2
                rw [hov] at hov1;exact absurd hov1 (by decide)
          rw [if_neg hov0,if_pos hov1];simp only [WP.spec_ok]
          refine ⟨⟨by rw [hstart];exact hk4,by rw [hend1];exact hend,
            by decide,?_,?_⟩,by rw [hstart];clear*- hk4;omega⟩
          · have htM:(t1.val+word b s.1.start.val+s.2.2.val)*2^(64*s.1.start.val)=(word a s.1.start.val+1*2^64)*2^(64*s.1.start.val):=by
              rw [ht]
            have key:=q33 hinv' htM;rw [hstart];exact q79 hvaleq hmod0 hBmod hAmod key
          · intro i hi hi4
            obtain ⟨-,hwords,-⟩:=hresult1;rw [hwords i hi4 (by rw [hstart] at hi;exact (Nat.ne_of_lt hi).symm)]
            exact hz i (by rw [hstart] at hi;exact Nat.le_of_succ_le hi) hi4
        · have ht:t1.val+word b s.1.start.val+s.2.2.val=word a s.1.start.val+0*2^64:=by
            by_cases hxy:x.val < y.val
            · have hov:ov0=true:=by
                have h:=ht0;rw [if_pos hxy] at h;exact h.2
              exact absurd hov hov0
            · have e0:t0.val=x.val-y.val:=by
                have h:=ht0;rw [if_neg hxy] at h;exact h.1
              by_cases h2:t0.val < s.2.2.val
              · have hov:ov1=true:=by
                  have h:=ht1;rw [if_pos h2] at h;exact h.2
                exact absurd hov hov1
              · have e1:t1.val=t0.val-s.2.2.val:=by
                  have h:=ht1;rw [if_neg h2] at h;exact h.1
                omega
          rw [if_neg hov0,if_neg hov1];simp only [WP.spec_ok]
          refine ⟨⟨by rw [hstart];exact hk4,by rw [hend1];exact hend,
            by decide,?_,?_⟩,by rw [hstart];clear*- hk4;omega⟩
          · have htM:(t1.val+word b s.1.start.val+s.2.2.val)*2^(64*s.1.start.val)=(word a s.1.start.val+0*2^64)*2^(64*s.1.start.val):=by
              rw [ht]
            have key:=q33 hinv' htM;rw [hstart];exact q79 hvaleq hmod0 hBmod hAmod key
          · intro i hi hi4
            obtain ⟨-,hwords,-⟩:=hresult1;rw [hwords i hi4 (by rw [hstart] at hi;exact (Nat.ne_of_lt hi).symm)]
            exact hz i (by rw [hstart] at hi;exact Nat.le_of_succ_le hi) hi4
    · rw [if_neg (by rw [hend];exact hk4:¬s.1.start.val < s.1.end.val)] at ho
      obtain ⟨rfl,-⟩:=ho;change Aeneas.Std.WP.spec (ok (ControlFlow.done s.2.1)) _;rw [Aeneas.Std.WP.spec_ok];have hk':s.1.start.val=4:=Nat.le_antisymm hk (Nat.le_of_not_lt hk4);have hinv2:q148 s.2.1+q148 b=q148 a+s.2.2.val*2^256:=by
        have h:=hinv;rw [hk'] at h;have e1:q148 s.2.1%2^(64*4)=q148 s.2.1:=Nat.mod_eq_of_lt (q117 s.2.1);have e2:q148 b%2^(64*4)=q148 b:=Nat.mod_eq_of_lt (q117 b);have e3:q148 a%2^(64*4)=q148 a:=Nat.mod_eq_of_lt (q117 a);rw [e1,e2,e3] at h;exact h
      omega
  · exact ⟨hk,hend,hc,hinv,hz⟩
lemma q150 {a b w:U256} (h:math.u256_math.U256Muldiv.sub a b=ok w):q148 w+q148 b=q148 a∨q148 w+q148 b=q148 a+2^256:=by
  unfold math.u256_math.U256Muldiv.sub at h;obtain ⟨result,hresult,h⟩:=q89 h;have hr:q148 result=0:=by
    have:=q137 result (q128 0#u128 0#u128) hresult;simpa using this
  have hwords:∀i,i < 4 → word result i=0:=by
    intro i hi;have h0:=q135 result 0 (by norm_num)
    have h1:=q135 result 1 (by norm_num)
    have h2:=q135 result 2 (by norm_num)
    have h3:=q135 result 3 (by norm_num)
    rw [q125] at hr
    interval_cases i <;> omega
  simp only [math.u256_math.NUM_WORDS] at h;exact q137 w (q63 a b _ result 0#u64 (by decide) (by decide) (by decide) (by simp [hr,Nat.mod_one]) (fun i _ hi=>hwords i hi)) h
lemma q78 (w:U256) (i:Usize) (hi:i.val < 4) (z:U64) (hz:z=w.items.val[i.val]'(by rw [w.items.property];exact hi)):z.val=word w i.val:=by
  obtain ⟨a,b,c,d,hw⟩:=q149 w
  set k:=i.val with hkdef
  have hk4:k < 4:=hi
  interval_cases k <;> simp [word,hw,hz,← hkdef]
theorem q27 (w:U256) (iter:core.ops.range.Range Usize) (hk:iter.start.val ≤ 4) (hend:iter.end.val=4) (hz:∀i,i < iter.start.val → word w i=0):math.u256_math.U256Muldiv.is_zero_loop iter w
     ⦃b=>(b=true ↔ q148 w=0)⦄:=by
  unfold math.u256_math.U256Muldiv.is_zero_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.ops.range.Range Usize=>4-s.start.val)
    (inv:=fun s:core.ops.range.Range Usize=>s.start.val ≤ 4∧s.end.val=4∧∀i,i < s.start.val → word w i=0)
    (post:=fun b:Bool=>(b=true ↔ q148 w=0))
    (body:=fun s=>math.u256_math.U256Muldiv.is_zero_loop.body w s)
    (x:=iter)
  · intro s hs
    obtain ⟨hk,hend,hz⟩:=hs;unfold math.u256_math.U256Muldiv.is_zero_loop.body
    apply Aeneas.Std.WP.spec_bind (q39 s)
    intro ⟨o,iter1⟩ ho
    by_cases hk4:s.start.val < 4
    · rw [if_pos (by omega:s.start.val < s.end.val)] at ho
      obtain ⟨rfl,hstart,hend1⟩:=ho;change iter1.start.val=s.start.val+1 at hstart;change iter1.end=s.end at hend1
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec w.items s.start (by
          simp [Array.length];omega))
      intro i1 hi1;have hi1':i1.val=word w s.start.val:=q78 w s.start hk4 i1 hi1
      by_cases hi1z:i1 != 0#u64
      · rw [if_pos hi1z]
        simp only [WP.spec_ok]
        constructor
        · intro hcon;simp at hcon
        · intro hval
          exfalso
          have h0:=q135 w 0 (by norm_num)
          have h1:=q135 w 1 (by norm_num)
          have h2:=q135 w 2 (by norm_num)
          have h3:=q135 w 3 (by norm_num)
          rw [q125] at hval;have hne:word w s.start.val ≠ 0:=by
            intro hcon;have hz0:i1=0#u64:=UScalar.eq_of_val_eq (by simp [hi1',hcon])
            rw [hz0] at hi1z;simp at hi1z
          set k:=s.start.val with hkdef
          have hk4':k < 4:=hk4
          interval_cases k <;> omega
      · rw [if_neg hi1z]
        simp only [WP.spec_ok]
        refine ⟨⟨by omega,by rw [hend1];exact hend,?_⟩,by omega⟩
        intro i hi
        by_cases hie:i=s.start.val
        · subst hie
          have hi10:i1.val=0:=by simpa using hi1z
          omega
        · exact hz i (by omega)
    · rw [if_neg (by omega:¬s.start.val < s.end.val)] at ho
      obtain ⟨rfl,-⟩:=ho;change Aeneas.Std.WP.spec (ok (ControlFlow.done true)) _;rw [Aeneas.Std.WP.spec_ok];have hk':s.start.val=4:=by omega
      constructor
      · intro _
        have h0:=hz 0 (by omega)
        have h1:=hz 1 (by omega)
        have h2:=hz 2 (by omega)
        have h3:=hz 3 (by omega)
        rw [q125,h0,h1,h2,h3];simp
      · intro _;rfl
  · exact ⟨hk,hend,hz⟩
lemma q100 {w:U256} {b:Bool} (h:math.u256_math.U256Muldiv.is_zero w=ok b):(b=true ↔ q148 w=0):=by
  unfold math.u256_math.U256Muldiv.is_zero at h;simp only [math.u256_math.NUM_WORDS] at h;exact q137 b (q27 w _ (by decide) (by decide) (fun i hi=>by simp at hi)) h
theorem q70 (a b:U256) (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val ≤ 4) (heq:∀i,iter.iter.end.val ≤ i → i < 4 → word a i=word b i):math.u256_math.U256Muldiv.lte_loop iter a.items b
     ⦃r=>(r=true ↔ q148 a ≤ q148 b)⦄:=by
  unfold math.u256_math.U256Muldiv.lte_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)=>s.iter.end.val)
    (inv:=fun s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)=>s.iter.start.val=0∧s.iter.end.val ≤ 4∧∀i,s.iter.end.val ≤ i → i < 4 → word a i=word b i)
    (post:=fun r:Bool=>(r=true ↔ q148 a ≤ q148 b))
    (body:=fun s=>math.u256_math.U256Muldiv.lte_loop.body a.items b s)
    (x:=iter)
  · intro s hs
    obtain ⟨hstart,hend,heq⟩:=hs;unfold math.u256_math.U256Muldiv.lte_loop.body
    apply Aeneas.Std.WP.spec_bind (q17 s)
    intro ⟨o,iter1⟩ ho
    by_cases hk:0 < s.iter.end.val
    · rw [if_pos (by omega:s.iter.start.val < s.iter.end.val)] at ho
      obtain ⟨e,rfl,heval,hiter⟩:=ho;have he4:e.val < 4:=by omega
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec a.items e (by simp [Array.length];omega))
      intro i1 hi1
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec b.items e (by simp [Array.length];omega))
      intro i2 hi2;have hi1':i1.val=word a e.val:=q78 a e he4 i1 hi1;have hi2':i2.val=word b e.val:=q78 b e he4 i2 hi2;have hcmp:(lift (core.cmp.impls.OrdU64.cmp i1 i2):Result Ordering)⦃o1=>(o1=Ordering.lt ↔ i1.val < i2.val)∧(o1=Ordering.eq ↔ i1.val=i2.val)∧(o1=Ordering.gt ↔ i2.val < i1.val)⦄:=by
        simp only [lift,WP.spec_ok];simp [core.cmp.impls.OrdU64.cmp];exact ⟨compare_lt_iff_lt,compare_gt_iff_gt⟩
      apply Aeneas.Std.WP.spec_bind hcmp
      intro o1 ho1;have hwa0:=q135 a 0 (by norm_num)
      have hwa1:=q135 a 1 (by norm_num)
      have hwa2:=q135 a 2 (by norm_num)
      have hwa3:=q135 a 3 (by norm_num)
      have hwb0:=q135 b 0 (by norm_num)
      have hwb1:=q135 b 1 (by norm_num)
      have hwb2:=q135 b 2 (by norm_num)
      have hwb3:=q135 b 3 (by norm_num)
      have heq0:=heq 0;have heq1:=heq 1;have heq2:=heq 2;have heq3:=heq 3
      cases o1 with
      | lt =>
        simp only [WP.spec_ok]
        constructor
        · intro _
          have hlt:word a e.val < word b e.val:=by
            have:=ho1.1.mp rfl;omega
          set k:=e.val with hkdef
          have hk4':k < 4:=he4;rw [q125,q125]
          interval_cases k <;> omega
        · intro _;trivial
      | eq =>
        simp only [WP.spec_ok];have heqv:word a e.val=word b e.val:=by
          have:=ho1.2.1.mp rfl;omega
        refine ⟨⟨by rw [hiter];exact hstart,by
          have:iter1.iter.end.val=e.val:=by rw [hiter]
          omega,?_⟩,by
          have:iter1.iter.end.val=e.val:=by rw [hiter]
          omega⟩
        intro i hi hi4
        by_cases hie:i=e.val
        · subst hie;exact heqv
        · apply heq i _ hi4
          have:iter1.iter.end.val=e.val:=by rw [hiter]
          omega
      | gt =>
        simp only [WP.spec_ok]
        constructor
        · intro hcon;simp at hcon
        · intro hle
          exfalso
          have hgt:word b e.val < word a e.val:=by
            have:=ho1.2.2.mp rfl;omega
          set k:=e.val with hkdef
          have hk4':k < 4:=he4;rw [q125,q125] at hle
          interval_cases k <;> omega
    · rw [if_neg (by omega:¬s.iter.start.val < s.iter.end.val)] at ho
      obtain ⟨rfl,-⟩:=ho;change Aeneas.Std.WP.spec (ok (ControlFlow.done true)) _;rw [Aeneas.Std.WP.spec_ok];have hk':s.iter.end.val=0:=by omega
      constructor
      · intro _
        have h0:=heq 0 (by omega) (by norm_num)
        have h1:=heq 1 (by omega) (by norm_num)
        have h2:=heq 2 (by omega) (by norm_num)
        have h3:=heq 3 (by omega) (by norm_num)
        rw [q125,q125,h0,h1,h2,h3]
      · intro _;rfl
  · exact ⟨hstart,hend,heq⟩
lemma q147 {a b:U256} {r:Bool} (h:math.u256_math.U256Muldiv.lte a b=ok r):(r=true ↔ q148 a ≤ q148 b):=by
  unfold math.u256_math.U256Muldiv.lte at h;obtain ⟨s,hs,h⟩:=q89 h;simp only [lift,ok.injEq] at hs;subst hs;obtain ⟨iter,hiter,h⟩:=q89 h;have hiter':iter=⟨⟨0#usize,a.items.to_slice.len⟩⟩:=by
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default,ok.injEq] at hiter;exact hiter.symm
  have hstart:iter.iter.start.val=0:=by simp [hiter']
  have hend:iter.iter.end.val=4:=by
    rw [hiter'];simp [Array.to_slice,a.items.property]
  exact q137 r (q70 a b iter hstart (by omega) (fun i hi hi4=>by omega)) h
theorem q3 (w:U256) (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (result:U256) (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val ≤ 3) (h0:word result 0=0) (hwords:∀i,iter.iter.end.val < i → i < 4 → word result i=word w (i-1)):math.u256_math.U256Muldiv.shift_word_left_loop iter w result
     ⦃w'=>q148 w'+word w 3*2^256=q148 w*2^64⦄:=by
  unfold math.u256_math.U256Muldiv.shift_word_left_loop
  apply Aeneas.Std.loop.spec_decr_nat
    (measure:=fun s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256=>s.1.iter.end.val)
    (inv:=fun s:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256=>s.1.iter.start.val=0∧s.1.iter.end.val ≤ 3∧word s.2 0=0∧∀i,s.1.iter.end.val < i → i < 4 → word s.2 i=word w (i-1))
    (post:=fun w':U256=>q148 w'+word w 3*2^256=q148 w*2^64)
    (body:=fun s=>math.u256_math.U256Muldiv.shift_word_left_loop.body w s.1 s.2)
    (x:=(iter,result))
  · intro s hs
    obtain ⟨hstart,hend,h0,hwords⟩:=hs;unfold math.u256_math.U256Muldiv.shift_word_left_loop.body
    apply Aeneas.Std.WP.spec_bind (q17 s.1)
    intro ⟨o,iter1⟩ ho
    by_cases hk:0 < s.1.iter.end.val
    · rw [if_pos (by omega:s.1.iter.start.val < s.1.iter.end.val)] at ho
      obtain ⟨e,rfl,heval,hiter⟩:=ho;have he3:e.val < 3:=by omega
      apply Aeneas.Std.WP.spec_bind
        (Array.index_usize_spec w.items e (by simp [Array.length];omega))
      intro i1 hi1;have hi1':i1.val=word w e.val:=q78 w e (by omega) i1 hi1
      apply Aeneas.Std.WP.spec_bind (Usize.add_spec (x:=e) (y:=1#usize) (by
        cases System.Platform.numBits_eq with
        | inl hnb=>simp [Usize.max,Usize.numBits,hnb];omega
        | inr hnb=>simp [Usize.max,Usize.numBits,hnb];omega))
      intro i2 hi2;have hi2':i2.val=e.val+1:=hi2
      apply Aeneas.Std.WP.spec_bind
        (Array.update_spec s.2.items i2 i1 (by
          simp [Array.length];omega))
      intro a1 ha1;simp only [WP.spec_ok];have hword':∀i,i < 4 → word { items:=a1 } i=if i=i2.val then i1.val else word s.2 i:=by
        intro i hi;have hw':({ items:=a1 }:U256).items.val=s.2.items.val.set i2.val i1:=by simp [ha1]
        exact q127 hw' (by omega) i hi
      refine ⟨⟨by rw [hiter];exact hstart,by
        have:iter1.iter.end.val=e.val:=by rw [hiter]
        omega,?_,?_⟩,by
        have:iter1.iter.end.val=e.val:=by rw [hiter]
        omega⟩
      · rw [hword' 0 (by norm_num),if_neg (by omega)]
        exact h0
      · intro i hi hi4
        rw [hword' i hi4]
        by_cases hie:i=i2.val
        · rw [if_pos hie]
          have:i-1=e.val:=by omega
          rw [this];exact hi1'
        · rw [if_neg hie]
          apply hwords i _ hi4
          have:iter1.iter.end.val=e.val:=by rw [hiter]
          omega
    · rw [if_neg (by omega:¬s.1.iter.start.val < s.1.iter.end.val)] at ho
      obtain ⟨rfl,-⟩:=ho;change Aeneas.Std.WP.spec (ok (ControlFlow.done s.2)) _;rw [Aeneas.Std.WP.spec_ok];show q148 s.2+word w 3*2^256=q148 w*2^64;have hk':s.1.iter.end.val=0:=by omega
      have hw1:=hwords 1 (by omega) (by norm_num)
      have hw2:=hwords 2 (by omega) (by norm_num)
      have hw3:=hwords 3 (by omega) (by norm_num)
      simp only [Nat.reduceSub] at hw1 hw2 hw3;rw [q125,q125,h0,hw1,hw2,hw3]
      ring
  · exact ⟨hstart,hend,h0,hwords⟩
lemma q20 {w w':U256} (h:math.u256_math.U256Muldiv.shift_word_left w=ok w'):q148 w'+word w 3*2^256=q148 w*2^64:=by
  unfold math.u256_math.U256Muldiv.shift_word_left at h;obtain ⟨result,hresult,h⟩:=q89 h;obtain ⟨i,hi,h⟩:=q89 h;have hi':i.val=3:=by
    have:=q146 hi;simp [math.u256_math.NUM_WORDS] at this;omega
  obtain ⟨iter,hiter,h⟩:=q89 h;have hiter':iter=⟨⟨0#usize,i⟩⟩:=by
    simp only [core.iter.traits.iterator.Iterator.rev.trait_default,core.iter.traits.iterator.Iterator.rev.default,ok.injEq] at hiter;exact hiter.symm
  have hstart:iter.iter.start.val=0:=by simp [hiter']
  have hend:iter.iter.end.val=3:=by rw [hiter'];exact hi'
  have hr:q148 result=0:=by
    have:=q137 result (q128 0#u128 0#u128) hresult;simpa using this
  have hwords0:∀i,i < 4 → word result i=0:=by
    intro i hi4;have h0:=q135 result 0 (by norm_num)
    have h1:=q135 result 1 (by norm_num)
    have h2:=q135 result 2 (by norm_num)
    have h3:=q135 result 3 (by norm_num)
    rw [q125] at hr
    interval_cases i <;> omega
  exact q137 w' (q3 w iter result hstart (by omega) (hwords0 0 (by norm_num)) (fun i hi hi4=>by omega)) h
lemma q2 {w:U256} {o:Option U256} (h:math.u256_math.U256Muldiv.checked_shift_word_left w=ok o):(∀w',o=some w' → q148 w'=q148 w*2^64∧q148 w < 2^192)∧(o=none → 2^192 ≤ q148 w):=by
  unfold math.u256_math.U256Muldiv.checked_shift_word_left at h;obtain ⟨s,hs,h⟩:=q89 h;simp only [lift,ok.injEq] at hs;subst hs;obtain ⟨last,hlast,h⟩:=q89 h;have hlast':last=some (⟨word w 3,by
      have:=q135 w 3 (by norm_num)
      simp [U64.max,U64.numBits];omega⟩:U64):=by
    obtain ⟨a,b,c,d,hw⟩:=q149 w;simp [Array.to_slice,core.slice.Slice.last,hw] at hlast ⊢;rw [← hlast]
    congr 1
    apply UScalar.eq_of_val_eq
    show d.val=word w 3;simp [word,hw]
  rw [hlast'] at h;simp only [] at h
  by_cases hgt:(⟨word w 3,by
      have:=q135 w 3 (by norm_num)
      simp [U64.max,U64.numBits];omega⟩:U64) > 0#u64
  · rw [if_pos hgt] at h
    simp only [ok.injEq] at h;subst h
    constructor
    · intro w' hw';simp at hw'
    · intro _
      have h3:0 < word w 3:=hgt;have h0:=q135 w 0 (by norm_num)
      have h1:=q135 w 1 (by norm_num)
      have h2:=q135 w 2 (by norm_num)
      rw [q125];omega
  · rw [if_neg hgt] at h
    obtain ⟨w',hw',h⟩:=q89 h;simp only [ok.injEq] at h;subst h;have hshift:=q20 hw';have h3:word w 3=0:=by
      have:¬(0 < word w 3):=fun hcon=>hgt hcon;omega
    constructor
    · intro w'' hw''
      injection hw'' with hw''
      subst hw''
      constructor
      · omega
      · have h0:=q135 w 0 (by norm_num)
        have h1:=q135 w 1 (by norm_num)
        have h2:=q135 w 2 (by norm_num)
        rw [q125,h3];omega
    · intro hcon;simp at hcon
lemma q29 {w:U256}
    {r:core.result.Result U128 errors.ErrorCode}
    (h:math.u256_math.U256Muldiv.try_into_u128 w=ok r):(∀v,r=.Ok v → v.val=q148 w)∧(∀e,r=.Err e → 2^128 ≤ q148 w):=by
  unfold math.u256_math.U256Muldiv.try_into_u128 at h;obtain ⟨i,hi,h⟩:=q89 h;have hi':=q137 i (q57 w) hi;obtain ⟨hi4,hilt,hi0,hige⟩:=hi'
  by_cases hgt:i > 2#usize
  · rw [if_pos hgt] at h
    simp only [ok.injEq] at h;subst h
    constructor
    · intro v hv;injection hv
    · intro e he
      have hi3:3 ≤ i.val:=hgt;have hge:=hige (by omega)
      have hpow:(2:ℕ)^(64*(i.val-1)) ≥ 2^128:=by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      omega
  · rw [if_neg hgt] at h
    obtain ⟨i1,hi1,h⟩:=q89 h;obtain ⟨i2,hi2,h⟩:=q89 h;obtain ⟨i3,hi3,h⟩:=q89 h;obtain ⟨i4,hi4',h⟩:=q89 h;obtain ⟨i5,hi5,h⟩:=q89 h;obtain ⟨i6,hi6,h⟩:=q89 h;simp only [ok.injEq] at h;subst h;have hi1':i1.val=word w 1:=q78 w 1#usize (by decide) i1
        (q137 i1 (Array.index_usize_spec w.items 1#usize (by
          simp [Array.length,w.items.property])) hi1)
    have hi2':i2.val=word w 1:=by rw [q108 hi2,hi1']
    simp only [math.u256_math.U64_RESOLUTION] at hi3;have hi3':=q114 hi3;have hi4'':i4.val=word w 0:=q78 w 0#usize (by decide) i4
        (q137 i4 (Array.index_usize_spec w.items 0#usize (by
          simp [Array.length,w.items.property])) hi4')
    have hi5':i5.val=word w 0:=by rw [q108 hi5,hi4'']
    have hi6':i6.val=i3.val ||| i5.val:=by
      simp only [lift,ok.injEq] at hi6;rw [← hi6];rfl
    have hi2le:i.val ≤ 2:=by
      by_contra hcon
      apply hgt
      show (2#usize).val < i.val;simp;omega
    have hw128:q148 w < 2^128:=by
      have hpow:(2:ℕ)^(64*i.val) ≤ 2^128:=by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      omega
    constructor
    · intro v hv
      injection hv with hv1
      subst hv1;have hw0:=q135 w 0 (by norm_num)
      have hw1:=q135 w 1 (by norm_num)
      have hw2:=q135 w 2 (by norm_num)
      have hw3:=q135 w 3 (by norm_num)
      have hi3eq:i3.val=(i2.val*2^64)%2^128:=hi3'.1;rw [hi6',hi3eq,hi2',hi5'];have hlt:word w 1*2^64 < 2^128:=by nlinarith
      rw [Nat.mod_eq_of_lt hlt,mul_comm (word w 1) (2^64),← Nat.two_pow_add_eq_or_of_lt hw0 (word w 1)];rw [q125] at hw128 ⊢;omega
    · intro e he;injection he
lemma q86 {n d q r:U256} {ru:Bool} (h:math.u256_math.U256Muldiv.div n d ru=ok (q,r)):0 < q148 d:=by
  unfold math.u256_math.U256Muldiv.div at h;obtain ⟨dividend,hdividend,h⟩:=q89 h;obtain ⟨quotient,hquotient,h⟩:=q89 h;obtain ⟨ndvd,hndvd,h⟩:=q89 h;obtain ⟨ndvs,hndvs,h⟩:=q89 h;have hndvs':=q137 ndvs (q57 d) hndvs
  by_cases h0:ndvs=0#usize
  · rw [h0] at h
    simp [massert] at h
  · have hpos:0 < ndvs.val:=by
      by_contra hcon
      apply h0
      apply UScalar.eq_of_val_eq
      simp [show ndvs.val=0 by omega]
    have hge:=hndvs'.2.2.2 hpos;have hpow:0 < 2^(64*(ndvs.val-1)):=by positivity
    omega
lemma q92 {n d q v r:ℕ} (hd:0 < d) (hqd:q*d+r=n) (hr:r < d):(v=q → r=0 → n ≤ v*d∧(v=0∨(v-1)*d < n))∧(v=q+1 → r ≠ 0 → n ≤ v*d∧(v=0∨(v-1)*d < n))∧(v=q → v*d ≤ n∧n < (v+1)*d):=by
  have hqd2:n < (q+1)*d:=by
    have:(q+1)*d=q*d+d:=by ring
    omega
  refine ⟨?_,?_,?_⟩
  · intro hv hr0;subst hv;subst hr0
    constructor
    · omega
    · by_cases hq0:v=0
      · left;exact hq0
      · right
        have h1:(v-1)*d=v*d-d:=by
          rw [Nat.sub_mul,one_mul]
        have hvd:d ≤ v*d:=Nat.le_mul_of_pos_left d (by omega)
        omega
  · intro hv hr0;subst hv
    constructor
    · have h1:(q+1)*d=q*d+d:=by ring
      omega
    · right
      have h1:(q+1-1)*d=q*d:=by simp
      omega
  · intro hv;subst hv
    exact ⟨by omega,hqd2⟩
lemma q10 {n d:U256} {ru:Bool}
    {r:core.result.Result U128 errors.ErrorCode}
    (h:math.bit_math.div_round_up_if_u256 n d ru=ok r):∀v,r=.Ok v → 0 < q148 d∧(if ru then q148 n ≤ v.val*q148 d∧(v.val=0∨(v.val-1)*q148 d < q148 n) else v.val*q148 d ≤ q148 n∧q148 n < (v.val+1)*q148 d):=by
  intro v hv;subst hv;unfold math.bit_math.div_round_up_if_u256 at h;obtain ⟨⟨quotient,remainder⟩,hdiv,h⟩:=q89 h;have hdiv':=q74 n d quotient remainder ru hdiv;have hdpos:=q86 hdiv;obtain ⟨result,hresult,h⟩:=q89 h;have htry:=q29 h;have hv':v.val=q148 result:=htry.1 v rfl;have hqd_eq:q148 quotient*q148 d+q148 n%q148 d=q148 n:=by
    rw [hdiv'.1,Nat.mul_comm];exact Nat.div_add_mod _ _
  have hmodlt0:q148 n%q148 d < q148 d:=Nat.mod_lt _ hdpos
  refine ⟨hdpos,?_⟩
  by_cases hru:ru=true
  · subst hru
    simp only [if_true] at hresult ⊢;obtain ⟨b,hb,hresult⟩:=q89 hresult;have hb':=q100 hb
    by_cases hbz:b=true
    · rw [if_pos hbz] at hresult
      simp only [ok.injEq] at hresult;subst hresult;have hrem:q148 remainder=0:=hb'.mp hbz;rw [hdiv'.2] at hrem;simp only [if_true] at hrem;have hdivmod:=Nat.div_add_mod (q148 n) (q148 d);have hmodlt:q148 n%q148 d < q148 d:=Nat.mod_lt _ hdpos;exact (q92 hdpos hqd_eq hmodlt0).1 hv' hrem
    · rw [if_neg hbz] at hresult
      obtain ⟨um,hum,hresult⟩:=q89 hresult;have hum':q148 um=1:=by
        have:=q137 um (q128 0#u128 1#u128) hum;simpa using this
      have hadd:=q151 hresult;have hrem:q148 remainder ≠ 0:=by
        intro hcon
        apply hbz
        exact hb'.mpr hcon
      rw [hdiv'.2] at hrem;simp only [if_true] at hrem;have hdivmod:=Nat.div_add_mod (q148 n) (q148 d);have hmodlt:q148 n%q148 d < q148 d:=Nat.mod_lt _ hdpos;have hvlt:v.val < 2^128:=by scalar_tac
      have hvq:v.val=q148 quotient+1:=by
        have hnlt:=q117 n;have hq_le:q148 quotient ≤ q148 quotient*q148 d:=Nat.le_mul_of_pos_right _ hdpos;omega
      exact (q92 hdpos hqd_eq hmodlt0).2.1 hvq hrem
  · have hruf:ru=false:=by
      cases ru with | false=>rfl | true=>exact absurd rfl hru
    subst hruf;simp only [reduceCtorEq,Bool.false_eq_true,if_false] at hresult ⊢;simp only [ok.injEq] at hresult;subst hresult;have hdivmod:=Nat.div_add_mod (q148 n) (q148 d);have hmodlt:q148 n%q148 d < q148 d:=Nat.mod_lt _ hdpos;exact (q92 hdpos hqd_eq hmodlt0).2.2 hv'
lemma q60 {p0 p1 L:U128} {ru:Bool}
    {r:core.result.Result Amt errors.ErrorCode}
    (h:math.token_math.try_get_amount_delta_a p0 p1 L ru=ok r):match r with
    | .Ok (.Valid v) =>
        DA L.val (max p0.val p1.val) (min p0.val p1.val) ru v.val
    | .Ok (.ExceedsMax _) =>
        (2^64-1)*(max p0.val p1.val*min p0.val p1.val) < L.val*(max p0.val p1.val-min p0.val p1.val)*2^64
    | .Err _=>True:=by
  unfold math.token_math.try_get_amount_delta_a at h;obtain ⟨⟨lo,hi⟩,hlohi,h⟩:=q89 h;have hlohi':=q66 hlohi;obtain ⟨diff,hdiff,h⟩:=q89 h;have hdiff':diff.val=max p0.val p1.val-min p0.val p1.val:=by
    have:=q146 hdiff;omega
  obtain ⟨um,hum,h⟩:=q89 h;have hum':q148 um=L.val*diff.val:=q91 hum;obtain ⟨o,ho,h⟩:=q89 h;have hchecked:=q2 ho;obtain ⟨r1,hr1,hrest⟩:=q89 h;unfold core.option.Option.ok_or at hr1
  cases o with
  | none =>
    simp only [ok.injEq] at hr1;subst hr1;simp only [branch] at hrest;simp only [bind_ok] at hrest
    cases r with
    | Err e=>trivial
    | Ok adu=>simp [from_residual] at hrest
  | some val =>
    simp only [ok.injEq] at hr1;subst hr1;simp only [branch] at hrest;simp only [bind_ok] at hrest;have h:=hrest;have hnum:q148 val=L.val*(max p0.val p1.val-min p0.val p1.val)*2^64:=by
      rw [(hchecked.1 val rfl).1,hum',hdiff']
    obtain ⟨den,hden,h⟩:=q89 h;have hden':q148 den=max p0.val p1.val*min p0.val p1.val:=by
      rw [q91 hden,hlohi'.2,hlohi'.1]
    obtain ⟨⟨quotient,remainder⟩,hdiv,h⟩:=q89 h;have hdiv':=q74 val den quotient remainder ru hdiv;have hdpos:0 < q148 den:=q86 hdiv;obtain ⟨result,hresult,h⟩:=q89 h;have hdivmod:=Nat.div_add_mod (q148 val) (q148 den);have hmodlt:q148 val%q148 den < q148 den:=Nat.mod_lt _ hdpos;have hq:=hdiv'.1;have hr:=hdiv'.2;have hres:∀v128,result=.Ok v128 → (if ru then q148 val ≤ v128.val*q148 den∧(v128.val=0∨(v128.val-1)*q148 den < q148 val) else v128.val*q148 den ≤ q148 val∧q148 val < (v128.val+1)*q148 den):=by
      intro v128 hv128;have hqd_eq:q148 quotient*q148 den+q148 val%q148 den=q148 val:=by
        rw [hq,Nat.mul_comm];exact Nat.div_add_mod _ _
      by_cases hru:ru=true
      · subst hru
        simp only [if_true] at hresult hr ⊢;obtain ⟨b,hb,hresult⟩:=q89 hresult;have hb':=q100 hb
        by_cases hbz:b=true
        · rw [if_pos hbz] at hresult
          have htry:=q29 hresult;have hv':v128.val=q148 quotient:=htry.1 v128 hv128;have hrem:q148 remainder=0:=hb'.mp hbz;exact (q92 hdpos hqd_eq hmodlt).1 hv' (by omega)
        · rw [if_neg hbz] at hresult
          obtain ⟨um1,hum1,hresult⟩:=q89 hresult;obtain ⟨um2,hum2,hresult⟩:=q89 hresult;have htry:=q29 hresult;have hv':v128.val=q148 um2:=htry.1 v128 hv128;have hum1':q148 um1=1:=by
            have:=q137 um1 (q128 0#u128 1#u128) hum1;simpa using this
          have hadd:=q151 hum2;have hrem:q148 remainder ≠ 0:=by
            intro hcon
            apply hbz
            exact hb'.mpr hcon
          have hvlt:v128.val < 2^128:=by scalar_tac
          have hvq:v128.val=q148 quotient+1:=by
            have hnlt:=q117 val;have hq_le:q148 quotient ≤ q148 quotient*q148 den:=Nat.le_mul_of_pos_right _ hdpos;omega
          exact (q92 hdpos hqd_eq hmodlt).2.1 hvq (by omega)
      · have hruf:ru=false:=by
          cases ru with | false=>rfl | true=>exact absurd rfl hru
        subst hruf;simp only [reduceCtorEq,Bool.false_eq_true,if_false] at hresult ⊢;have htry:=q29 hresult;have hv':v128.val=q148 quotient:=htry.1 v128 hv128;exact (q92 hdpos hqd_eq hmodlt).2.2 hv'
    have hresErr:∀e,result=.Err e → (2^64-1)*q148 den < q148 val:=by
      intro e he
      by_cases hru:ru=true
      · subst hru
        simp only [if_true] at hresult hr;obtain ⟨b,hb,hresult⟩:=q89 hresult;have hb':=q100 hb
        by_cases hbz:b=true
        · rw [if_pos hbz] at hresult
          have htry:=q29 hresult;have hge:=htry.2 e he;have hrem:q148 remainder=0:=hb'.mp hbz;have h1:2^128*q148 den ≤ q148 quotient*q148 den:=Nat.mul_le_mul_right _ hge;have h2:q148 quotient*q148 den ≤ q148 val:=by
            rw [hq];exact Nat.div_mul_le_self _ _
          have h3:(2^64-1)*q148 den < 2^128*q148 den:=(Nat.mul_lt_mul_right hdpos).mpr (by norm_num)
          omega
        · rw [if_neg hbz] at hresult
          obtain ⟨um1,hum1,hresult⟩:=q89 hresult;obtain ⟨um2,hum2,hresult⟩:=q89 hresult;have htry:=q29 hresult;have hge:=htry.2 e he;have hum1':q148 um1=1:=by
            have:=q137 um1 (q128 0#u128 1#u128) hum1;simpa using this
          have hadd:=q151 hum2;have hrem:q148 remainder ≠ 0:=by
            intro hcon
            apply hbz
            exact hb'.mpr hcon
          have hq64:2^64 ≤ q148 quotient:=by omega
          have h4:2^64*q148 den ≤ q148 quotient*q148 den:=Nat.mul_le_mul_right _ hq64;have h2:q148 quotient*q148 den ≤ q148 val:=by
            rw [hq];exact Nat.div_mul_le_self _ _
          have h5:(2^64-1)*q148 den < 2^64*q148 den:=(Nat.mul_lt_mul_right hdpos).mpr (by norm_num)
          omega
      · have hruf:ru=false:=by
          cases ru with | false=>rfl | true=>exact absurd rfl hru
        subst hruf;simp only [reduceCtorEq,Bool.false_eq_true,if_false] at hresult;have htry:=q29 hresult;have hge:=htry.2 e he;have h1:2^128*q148 den ≤ q148 quotient*q148 den:=Nat.mul_le_mul_right _ hge;have h2:q148 quotient*q148 den ≤ q148 val:=by
          rw [hq];exact Nat.div_mul_le_self _ _
        have h3:(2^64-1)*q148 den < 2^128*q148 den:=(Nat.mul_lt_mul_right hdpos).mpr (by norm_num)
        omega
    cases result with
    | Ok result1 =>
      have hspec:=hres result1 rfl;obtain ⟨i,hi,h⟩:=q89 h;have hi':i.val=2^64-1:=by
        have hcast:=q108 hi;show i.val=18446744073709551615;exact hcast
      by_cases hgt:result1 > i
      · rw [if_pos hgt] at h
        simp only [ok.injEq] at h;subst h;have hgt':2^64-1 < result1.val:=by
          have hgt2:i.val < result1.val:=hgt;omega
        cases ru with
        | true =>
          simp only [if_true] at hspec;obtain ⟨h1,h2⟩:=hspec;have h3:(2^64-1)*q148 den ≤ (result1.val-1)*q148 den:=Nat.mul_le_mul_right _ (by omega)
          omega
        | false =>
          simp only [reduceCtorEq,if_false] at hspec;obtain ⟨h1,h2⟩:=hspec;have h3:(2^64-1)*q148 den < result1.val*q148 den:=by
            apply Nat.mul_lt_mul_right hdpos |>.mpr
            omega
          omega
      · rw [if_neg hgt] at h
        obtain ⟨i1,hi1,h⟩:=q89 h;simp only [ok.injEq] at h;subst h;have hi1':=q105 hi1;have hle:result1.val ≤ 2^64-1:=by
          have:¬(i.val < result1.val):=fun hcon=>hgt hcon;omega
        have hi1v:i1.val=result1.val:=by omega
        have hlo0:0 < min p0.val p1.val:=by
          by_contra hcon
          have hmin0:min p0.val p1.val=0:=by omega
          rw [hmin0,Nat.mul_zero] at hden';omega
        simp only [DA]
        refine ⟨hlo0,?_⟩
        cases ru with
        | true =>
          simp only [if_true] at hspec ⊢;rw [hi1v,← hden',← hnum];exact hspec
        | false =>
          simp only [reduceCtorEq,Bool.false_eq_true,if_false] at hspec ⊢;rw [hi1v,← hden',← hnum];exact hspec
    | Err err =>
      simp only [ok.injEq] at h;subst h;have:=hresErr err rfl;omega
lemma q51 {p0 p1 L:U128} {ru:Bool}
    {r:core.result.Result U64 errors.ErrorCode}
    (h:math.token_math.get_amount_delta_a p0 p1 L ru=ok r):∀v,r=.Ok v → DA L.val (max p0.val p1.val) (min p0.val p1.val) ru v.val:=by
  intro v hv;subst hv;unfold math.token_math.get_amount_delta_a at h;obtain ⟨r1,hr1,h⟩:=q89 h;have hspec:=q60 hr1
  cases r1 with
  | Ok adu =>
    cases adu with
    | Valid v' =>
      simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;exact hspec
    | ExceedsMax e =>
      simp only [ok.injEq] at h
      injection h
  | Err e =>
    simp only [ok.injEq] at h
    injection h
lemma q120 {P L:U128} {amt:U64} {input:Bool}
    {r:core.result.Result U128 errors.ErrorCode}
    (hP:4295048016 ≤ P.val∧P.val ≤ 79226673515401279992447579055)
    (h:math.token_math.get_next_sqrt_price_from_a_round_up P L amt input=ok r):∀N,r=.Ok N → 4295048016 ≤ N.val∧N.val ≤ 79226673515401279992447579055∧(if input then N.val ≤ P.val∧L.val*(P.val-N.val)*2^64 ≤ amt.val*(P.val*N.val) else P.val ≤ N.val∧amt.val*(P.val*N.val) ≤ L.val*(N.val-P.val)*2^64∧((amt.val=0∧N.val=P.val)∨(N.val-1)*(L.val*2^64-amt.val*P.val) < L.val*P.val*2^64∧amt.val*P.val < L.val*2^64)):=by
  intro N hv;subst hv;unfold math.token_math.get_next_sqrt_price_from_a_round_up at h
  by_cases hamt:amt=0#u64
  · rw [if_pos hamt] at h
    simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;have hamtv:amt.val=0:=by rw [hamt];rfl
    refine ⟨hP.1,hP.2,?_⟩
    cases input
    · simp [hamtv]
    · simp [hamtv]
  · rw [if_neg hamt] at h
    obtain ⟨i,hi,h⟩:=q89 h;have hi':i.val=amt.val:=q108 hi;obtain ⟨product,hproduct,h⟩:=q89 h;have hproduct':q148 product=P.val*amt.val:=by
      have hmul:=q91 hproduct;rw [hi'] at hmul;exact hmul
    obtain ⟨um,hum,h⟩:=q89 h;have hum':q148 um=L.val*P.val:=q91 hum;obtain ⟨o,ho,h⟩:=q89 h;have hchecked:=q2 ho;obtain ⟨r1,hr1,hrest⟩:=q89 h;unfold core.option.Option.ok_or at hr1
    cases o with
    | none =>
      simp only [ok.injEq] at hr1;subst hr1;simp only [branch] at hrest;simp only [bind_ok] at hrest;simp [from_residual] at hrest
    | some val =>
      simp only [ok.injEq] at hr1;subst hr1;simp only [branch] at hrest;simp only [bind_ok] at hrest;have hnum:q148 val=L.val*P.val*2^64:=by
        rw [(hchecked.1 val rfl).1,hum']
      obtain ⟨um1,hum1,hrest⟩:=q89 hrest;have hum1':q148 um1=L.val:=by
        have:=q137 um1 (q128 0#u128 L) hum1;simpa using this
      obtain ⟨lsl,hlsl,hrest⟩:=q89 hrest;have hlsl':q148 lsl=L.val*2^64:=by
        have hshift:=q20 hlsl;have hL:L.val < 2^128:=by scalar_tac
        have hw3:word um1 3=0:=by
          have h0:=q135 um1 0 (by norm_num)
          have h1:=q135 um1 1 (by norm_num)
          have h2:=q135 um1 2 (by norm_num)
          have h3:=q135 um1 3 (by norm_num)
          rw [q125] at hum1';omega
        omega
      have hamtv:0 < amt.val:=by
        by_contra hcon
        apply hamt
        apply UScalar.eq_of_val_eq
        simp [show amt.val=0 by omega]
      cases input with
      | true =>
        simp only [if_true] at hrest ⊢;obtain ⟨den,hden,hrest⟩:=q89 hrest;have hden':q148 den=L.val*2^64+P.val*amt.val:=by
          have hadd:=q151 hden;have hlt1:q148 lsl < 2^192:=by
            have hL:L.val < 2^128:=by scalar_tac
            omega
          have hlt2:q148 product < 2^160:=by
            have hamt64:amt.val < 2^64:=by scalar_tac
            nlinarith [hP.2]
          omega
        obtain ⟨r1,hN',hrest⟩:=q89 hrest
        cases r1 with
        | Err e =>
          simp only [branch,bind_ok] at hrest;simp [from_residual] at hrest
        | Ok N' =>
          simp only [branch,bind_ok] at hrest;have hspec:=q10 hN' N' rfl;simp only [if_true] at hspec;obtain ⟨hdpos,hle,hlt⟩:=hspec
          by_cases hmin:N' < math.tick_math.MIN_SQRT_PRICE_X64
          · rw [if_pos hmin] at hrest
            simp only [ok.injEq] at hrest
            injection hrest
          · rw [if_neg hmin] at hrest
            by_cases hmax:N' > math.tick_math.MAX_SQRT_PRICE_X64
            · rw [if_pos hmax] at hrest
              simp only [ok.injEq] at hrest
              injection hrest
            · rw [if_neg hmax] at hrest
              simp only [ok.injEq,core.result.Result.Ok.injEq] at hrest;subst hrest;have hNmin:4295048016 ≤ N'.val:=by
                have:¬(N'.val < 4295048016):=by
                  intro hcon
                  apply hmin
                  show N'.val < (math.tick_math.MIN_SQRT_PRICE_X64).val;simp [math.tick_math.MIN_SQRT_PRICE_X64];exact hcon
                omega
              have hNmax:N'.val ≤ 79226673515401279992447579055:=by
                have:¬(79226673515401279992447579055 < N'.val):=by
                  intro hcon
                  apply hmax
                  show (math.tick_math.MAX_SQRT_PRICE_X64).val < N'.val;simp [math.tick_math.MAX_SQRT_PRICE_X64];exact hcon
                omega
              refine ⟨hNmin,hNmax,?_,?_⟩
              · by_contra hcon
                push Not at hcon
                have h1:(N'.val-1)*q148 den < q148 val:=by
                  cases hlt with
                  | inl h0=>omega
                  | inr h0=>exact h0
                have h2:P.val*q148 den ≤ (N'.val-1)*q148 den:=Nat.mul_le_mul_right _ (by omega)
                nlinarith [hdpos,hP.1]
              · have e1:amt.val*(P.val*N'.val)=N'.val*(P.val*amt.val):=by ring
                have e2:L.val*N'.val*2^64=N'.val*(L.val*2^64):=by ring
                have e3:N'.val*q148 den=N'.val*(L.val*2^64)+N'.val*(P.val*amt.val):=by
                  rw [hden',Nat.mul_add]
                have hRHS:L.val*(P.val-N'.val)*2^64=L.val*P.val*2^64-L.val*N'.val*2^64:=by
                  rw [Nat.mul_sub,Nat.sub_mul]
                rw [hRHS];omega
      | false =>
        simp only [reduceCtorEq,if_false] at hrest ⊢;obtain ⟨b,hb,hrest⟩:=q89 hrest;have hb':=q147 hb
        by_cases hbt:b=true
        · rw [if_pos hbt] at hrest
          simp only [ok.injEq] at hrest
          injection hrest
        · rw [if_neg hbt] at hrest
          have hlt:q148 product < q148 lsl:=by
            by_contra hcon
            apply hbt
            exact hb'.mpr (by omega)
          obtain ⟨den,hden,hrest⟩:=q89 hrest;have hden':q148 den=L.val*2^64-P.val*amt.val:=by
            have hsub:=q150 hden;have hdlt:=q117 den;omega
          obtain ⟨r1,hN',hrest⟩:=q89 hrest
          cases r1 with
          | Err e =>
            simp only [branch,bind_ok] at hrest;simp [from_residual] at hrest
          | Ok N' =>
            simp only [branch,bind_ok] at hrest;have hspec:=q10 hN' N' rfl;simp only [if_true] at hspec;obtain ⟨hdpos,hle,hlt2⟩:=hspec
            by_cases hmin:N' < math.tick_math.MIN_SQRT_PRICE_X64
            · rw [if_pos hmin] at hrest
              simp only [ok.injEq] at hrest
              injection hrest
            · rw [if_neg hmin] at hrest
              by_cases hmax:N' > math.tick_math.MAX_SQRT_PRICE_X64
              · rw [if_pos hmax] at hrest
                simp only [ok.injEq] at hrest
                injection hrest
              · rw [if_neg hmax] at hrest
                simp only [ok.injEq,core.result.Result.Ok.injEq] at hrest;subst hrest;have hNmin:4295048016 ≤ N'.val:=by
                  have:¬(N'.val < 4295048016):=by
                    intro hcon
                    apply hmin
                    show N'.val < (math.tick_math.MIN_SQRT_PRICE_X64).val;simp [math.tick_math.MIN_SQRT_PRICE_X64];exact hcon
                  omega
                have hNmax:N'.val ≤ 79226673515401279992447579055:=by
                  have:¬(79226673515401279992447579055 < N'.val):=by
                    intro hcon
                    apply hmax
                    show (math.tick_math.MAX_SQRT_PRICE_X64).val < N'.val;simp [math.tick_math.MAX_SQRT_PRICE_X64];exact hcon
                  omega
                refine ⟨hNmin,hNmax,?_,?_,Or.inr ⟨?_,by rw [Nat.mul_comm];omega⟩⟩
                · by_contra hcon
                  push Not at hcon
                  have h1:N'.val*q148 den ≤ P.val*q148 den:=Nat.mul_le_mul_right _ (by omega)
                  have hden2:q148 den+P.val*amt.val=L.val*2^64:=by
                    omega
                  have e3:P.val*q148 den+P.val*(P.val*amt.val)=P.val*(L.val*2^64):=by
                    rw [← Nat.mul_add,hden2]
                  have e2:P.val*(L.val*2^64)=L.val*P.val*2^64:=by
                    ring
                  have hpos:0 < P.val*(P.val*amt.val):=Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hamtv)
                  omega
                · have hden2:q148 den+P.val*amt.val=L.val*2^64:=by
                    omega
                  have e1:amt.val*(P.val*N'.val)=N'.val*(P.val*amt.val):=by ring
                  have e2:L.val*N'.val*2^64=N'.val*(L.val*2^64):=by ring
                  have e3:N'.val*q148 den+N'.val*(P.val*amt.val)=N'.val*(L.val*2^64):=by
                    rw [← Nat.mul_add,hden2]
                  have hRHS:L.val*(N'.val-P.val)*2^64=L.val*N'.val*2^64-L.val*P.val*2^64:=by
                    rw [Nat.mul_sub,Nat.sub_mul]
                  rw [hRHS];omega
                · cases hlt2 with
                  | inl h0=>omega
                  | inr h0 =>
                    have hden'':q148 den=L.val*2^64-amt.val*P.val:=by
                      rw [hden',Nat.mul_comm P.val amt.val]
                    rw [← hden'',← hnum];exact h0
    @[reducible] def feeCeil (amount_in amount_out1:U64) (fee_rate:U16) (N:U128):Result (core.result.Result math.swap_math.SwapStepComputation errors.ErrorCode):=do
    let i3 ← lift (UScalar.cast .U128 amount_in)
    let i4 ← lift (UScalar.cast .U128 fee_rate)
    let i5 ← lift (UScalar.cast .U128 fee_rate)
    let i6 ← math.token_math.FEE_RATE_MUL_VALUE-i5
    let r5 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
    let cf5 ← branch r5
    match cf5 with
    | .Continue val5 =>
      let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
      let cf6 ← branch r6
      match cf6 with
      | .Continue val6 =>
        ok (core.result.Result.Ok { amount_in,amount_out:=amount_out1,next_price:=N,fee_amount:=val6 })
      | .Break residual =>
        from_residual
          math.swap_math.SwapStepComputation
          errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
    | .Break residual =>
      from_residual
        math.swap_math.SwapStepComputation (core.convert.FromSame errors.ErrorCode) residual
    @[reducible] def swapTail (E:Bool) (fin fout amount:U64) (fee_rate:U16) (N T:U128):Result (core.result.Result math.swap_math.SwapStepComputation errors.ErrorCode):=do
    let (amount_in,amount_out) ← if E then ok (fin,fout) else ok (fout,fin)
    let amount_out1 ← if E then ok amount_out
      else if amount_out > amount then ok amount else ok amount_out
    if E then
      if N=T then feeCeil amount_in amount_out1 fee_rate N
      else do
        let fee_amount ← amount-amount_in
        ok (core.result.Result.Ok { amount_in,amount_out:=amount_out1,next_price:=N,fee_amount })
    else feeCeil amount_in amount_out1 fee_rate N
    def TailPost (E:Bool) (fin fout amount:U64) (fee_rate:U16) (N T:U128) (s:math.swap_math.SwapStepComputation):Prop:=s.next_price=N∧(E=true → s.amount_in=fin∧s.amount_out=fout)∧(E=false → s.amount_in=fout∧s.amount_out.val ≤ fin.val∧s.amount_out.val ≤ amount.val)∧((E=true∧N ≠ T) → s.fee_amount.val=amount.val-fin.val∧fin.val ≤ amount.val)∧(¬(E=true∧N ≠ T) → s.amount_in.val*fee_rate.val ≤ s.fee_amount.val*(1000000-fee_rate.val)∧(s.fee_amount.val=0∨(s.fee_amount.val-1)*(1000000-fee_rate.val) < s.amount_in.val*fee_rate.val))
lemma q87 {amount_in amount_out1:U64} {fee_rate:U16}
    {N:U128} {s:math.swap_math.SwapStepComputation}
    (h:feeCeil amount_in amount_out1 fee_rate N=ok (.Ok s)):s.amount_in=amount_in∧s.amount_out=amount_out1∧s.next_price=N∧amount_in.val*fee_rate.val ≤ s.fee_amount.val*(1000000-fee_rate.val)∧(s.fee_amount.val=0∨(s.fee_amount.val-1)*(1000000-fee_rate.val) < amount_in.val*fee_rate.val):=by
  unfold feeCeil at h;obtain ⟨i3,hi3,h⟩:=q89 h;obtain ⟨i4,hi4,h⟩:=q89 h;obtain ⟨i5,hi5,h⟩:=q89 h;obtain ⟨i6,hi6,h⟩:=q89 h;have hi3':i3.val=amount_in.val:=q108 hi3;have hi4':i4.val=fee_rate.val:=q109 hi4;have hi5':i5.val=fee_rate.val:=q109 hi5;have hi6':i6.val=1000000-fee_rate.val:=by
    have:=q146 hi6;simp [math.token_math.FEE_RATE_MUL_VALUE] at this;have hf:fee_rate.val < 65536:=by scalar_tac
    omega
  obtain ⟨r5,hval5,h⟩:=q89 h
  cases r5 with
  | Err e =>
    simp only [branch,bind_ok] at h;simp [from_residual] at h
  | Ok val5 =>
    simp only [branch,bind_ok] at h;have hspec:=q7 hval5 val5 rfl;simp only [if_true] at hspec;obtain ⟨r6,hval6,h⟩:=q89 h
    cases r6 with
    | Err e =>
      simp only [branch,bind_ok] at h;simp only [from_residual] at h;obtain ⟨v,hv,h⟩:=q89 h;simp at h
    | Ok val6 =>
      simp only [branch,bind_ok] at h;have hval6':=(try_from128_64' hval6).1 val6 rfl;simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;obtain ⟨-,hle,hlt⟩:=hspec;rw [hi3',hi4',hi6',← hval6'] at hle hlt;exact ⟨rfl,rfl,rfl,hle,hlt⟩
lemma q81 {E:Bool} {fin fout amount:U64} {fee_rate:U16}
    {N T:U128} {s:math.swap_math.SwapStepComputation}
    (h:swapTail E fin fout amount fee_rate N T=ok (.Ok s)):TailPost E fin fout amount fee_rate N T s:=by
  unfold swapTail at h;obtain ⟨⟨amount_in,amount_out⟩,hpair,h⟩:=q89 h;obtain ⟨amount_out1,hcap,h⟩:=q89 h
  cases E with
  | true =>
    simp only [if_true,ok.injEq,Prod.mk.injEq] at hpair;obtain ⟨rfl,rfl⟩:=hpair;simp only [if_true,ok.injEq] at hcap;subst hcap
    by_cases hNT:N=T
    · rw [if_pos rfl,if_pos hNT] at h
      have hfee:=q87 h;obtain ⟨h1,h2,h3,h4,h5⟩:=hfee
      refine ⟨h3,fun _=>⟨h1,h2⟩,fun hcon=>by simp at hcon,fun hcon=>absurd hcon.2 (by simp [hNT]),fun _=>?_⟩
      rw [h1];exact ⟨h4,h5⟩
    · rw [if_pos rfl,if_neg hNT] at h
      obtain ⟨fee_amount,hfee,h⟩:=q89 h;simp only [ok.injEq,core.result.Result.Ok.injEq] at h;subst h;have hfee':=q146 hfee
      refine ⟨rfl,fun _=>⟨rfl,rfl⟩,fun hcon=>by simp at hcon,fun _=>⟨hfee'.1,hfee'.2⟩,fun hcon=>absurd ⟨rfl,hNT⟩ hcon⟩
  | false =>
    simp only [Bool.false_eq_true,if_false,ok.injEq,Prod.mk.injEq] at hpair;obtain ⟨rfl,rfl⟩:=hpair;simp only [reduceCtorEq,if_false] at hcap
    by_cases hgt:fin > amount
    · rw [if_pos hgt] at hcap
      simp only [ok.injEq] at hcap;subst hcap;rw [if_neg (by simp)] at h
      have hfee:=q87 h;obtain ⟨h1,h2,h3,h4,h5⟩:=hfee
      refine ⟨h3,fun hcon=>by simp at hcon,fun _=>⟨h1,?_,?_⟩,fun hcon=>by simp at hcon,fun _=>?_⟩
      · rw [h2]
        have:amount.val < fin.val:=hgt;omega
      · rw [h2]
      · rw [h1]
        exact ⟨h4,h5⟩
    · rw [if_neg hgt] at hcap
      simp only [ok.injEq] at hcap;subst hcap;rw [if_neg (by simp)] at h
      have hfee:=q87 h;obtain ⟨h1,h2,h3,h4,h5⟩:=hfee
      refine ⟨h3,fun hcon=>by simp at hcon,fun _=>⟨h1,?_,?_⟩,fun hcon=>by simp at hcon,fun _=>?_⟩
      · rw [h2]
      · rw [h2]
        have:¬(amount.val < fin.val):=fun hcon=>hgt hcon;omega
      · rw [h1]
        exact ⟨h4,h5⟩
@[reducible] def q129 (E D:Bool) (adu:Amt) (P N T L:U128) (amount:U64) (fee_rate:U16):Result (core.result.Result math.swap_math.SwapStepComputation errors.ErrorCode):=do
  let r3 ← math.swap_math.get_amount_unfixed_delta P N L E D
  let cf3 ← branch r3
  match cf3 with
  | .Continue fout =>
    if N=T then
      let b1 ← math.token_math.AmountDeltaU64.exceeds_max adu
      if b1 then
        let r4 ← math.swap_math.get_amount_fixed_delta P N L E D
        let cf4 ← branch r4
        match cf4 with
        | .Continue fin=>swapTail E fin fout amount fee_rate N T
        | .Break residual =>
          from_residual
            math.swap_math.SwapStepComputation (core.convert.FromSame errors.ErrorCode) residual
      else do
        let fin ← math.token_math.AmountDeltaU64.value adu
        swapTail E fin fout amount fee_rate N T
    else
      let r4 ← math.swap_math.get_amount_fixed_delta P N L E D
      let cf4 ← branch r4
      match cf4 with
      | .Continue fin=>swapTail E fin fout amount fee_rate N T
      | .Break residual =>
        from_residual
          math.swap_math.SwapStepComputation (core.convert.FromSame errors.ErrorCode) residual
  | .Break residual =>
    from_residual
      math.swap_math.SwapStepComputation (core.convert.FromSame errors.ErrorCode) residual
lemma q82 {E D:Bool} {adu:Amt} {P N T L:U128}
    {amount:U64} {fee_rate:U16}
    {s:math.swap_math.SwapStepComputation}
    (h:q129 E D adu P N T L amount fee_rate=ok (.Ok s)):∃fin fout,math.swap_math.get_amount_unfixed_delta P N L E D=ok (.Ok fout)∧((adu=.Valid fin∧N=T)∨math.swap_math.get_amount_fixed_delta P N L E D=ok (.Ok fin))∧TailPost E fin fout amount fee_rate N T s:=by
  unfold q129 at h;obtain ⟨r3,hfout,h⟩:=q89 h
  cases r3 with
  | Err e =>
    simp only [branch,bind_ok] at h;simp [from_residual] at h
  | Ok fout =>
    simp only [branch,bind_ok] at h
    by_cases hNT:N=T
    · rw [if_pos hNT] at h
      obtain ⟨b1,hb1,h⟩:=q89 h
      cases adu with
      | Valid fin0 =>
        have hb1':b1=false:=by
          unfold math.token_math.AmountDeltaU64.exceeds_max at hb1;simpa using hb1
        rw [hb1'] at h;simp only [reduceCtorEq,if_false] at h;obtain ⟨fin,hfin,h⟩:=q89 h;have hfin':fin0=fin:=by
          unfold math.token_math.AmountDeltaU64.value at hfin;simpa using hfin
        subst hfin';exact ⟨fin0,fout,hfout,Or.inl ⟨rfl,hNT⟩,q81 h⟩
      | ExceedsMax e =>
        have hb1':b1=true:=by
          unfold math.token_math.AmountDeltaU64.exceeds_max at hb1;simpa using hb1
        rw [hb1'] at h;simp only [if_true] at h;obtain ⟨r4,hfin,h⟩:=q89 h
        cases r4 with
        | Err e =>
          simp only [branch,bind_ok] at h;simp [from_residual] at h
        | Ok fin =>
          simp only [branch,bind_ok] at h;exact ⟨fin,fout,hfout,Or.inr hfin,q81 h⟩
    · rw [if_neg hNT] at h
      obtain ⟨r4,hfin,h⟩:=q89 h
      cases r4 with
      | Err e =>
        simp only [branch,bind_ok] at h;simp [from_residual] at h
      | Ok fin =>
        simp only [branch,bind_ok] at h;exact ⟨fin,fout,hfout,Or.inr hfin,q81 h⟩
lemma q56 {den num C v:ℕ} (hden:0 < den) (hnum:num ≤ C*den) (h:num ≤ v*den∧(v=0∨(v-1)*den < num)):v ≤ C:=by
  by_contra hcon
  push Not at hcon
  have h1:C*den ≤ (v-1)*den:=Nat.mul_le_mul_right den (by omega)
  omega
lemma q31 {E D:Bool} {P N L:U128} {fin:U64} (h:math.swap_math.get_amount_fixed_delta P N L E D=ok (.Ok fin)):if D=E then DA L.val (max P.val N.val) (min P.val N.val) E fin.val
    else DB L.val (max P.val N.val) (min P.val N.val) E fin.val:=by
  unfold math.swap_math.get_amount_fixed_delta at h
  cases D <;> cases E <;> simp only [reduceCtorEq,if_true,if_false,Bool.false_eq_true] at h ⊢ <;> first
      | exact q51 h fin rfl
      | exact q46 h fin rfl
lemma q24 {E D:Bool} {P N L:U128} {fout:U64} (h:math.swap_math.get_amount_unfixed_delta P N L E D=ok (.Ok fout)):if D=E then DB L.val (max P.val N.val) (min P.val N.val) (!E) fout.val
    else DA L.val (max P.val N.val) (min P.val N.val) (!E) fout.val:=by
  unfold math.swap_math.get_amount_unfixed_delta at h
  cases D <;> cases E <;> simp only [reduceCtorEq,if_true,if_false,Bool.false_eq_true] at h ⊢ <;> first
      | exact q51 h fout rfl
      | exact q46 h fout rfl
def q138 (E D:Bool) (P T L:U128) (adu:Amt):Prop:=match adu with
  | .Valid v =>
      if D=E then DA L.val (max P.val T.val) (min P.val T.val) E v.val
      else DB L.val (max P.val T.val) (min P.val T.val) E v.val
  | .ExceedsMax _ =>
      if D=E then
        (2^64-1)*(max P.val T.val*min P.val T.val) < L.val*(max P.val T.val-min P.val T.val)*2^64
      else (2^64-1)*2^64 < L.val*(max P.val T.val-min P.val T.val)
lemma q52 {E D:Bool} {P T L:U128} {adu:Amt} (h:math.swap_math.try_get_amount_fixed_delta P T L E D=ok (.Ok adu)):q138 E D P T L adu:=by
  unfold math.swap_math.try_get_amount_fixed_delta at h
  cases D <;> cases E <;> simp only [reduceCtorEq,if_true,if_false,Bool.false_eq_true] at h <;> first
      | (have hspec:=q60 h
         cases adu <;> simpa [q138] using hspec)
      | (have hspec:=q50 h
         cases adu <;> simpa [q138] using hspec)
lemma q94 {fin fee amount f M:ℕ} (hM:0 < M) (hf:f ≤ M) (hfin100:fin*M ≤ amount*(M-f)) (hceil1:fin*f ≤ fee*(M-f)) (hceil2:fee=0∨(fee-1)*(M-f) < fin*f):fin+fee ≤ amount:=by
  have hfinle:fin ≤ amount:=by
    by_contra hc
    push Not at hc
    have h1:amount*M < fin*M:=(Nat.mul_lt_mul_right hM).mpr hc;have h2:amount*(M-f) ≤ amount*M:=Nat.mul_le_mul_left amount (Nat.sub_le M f);omega
  by_contra hcon
  push Not at hcon
  have h1:(amount-fin)*(M-f) ≤ (fee-1)*(M-f):=Nat.mul_le_mul_right _ (by omega)
  have hexp:(amount-fin)*(M-f)=amount*(M-f)-fin*(M-f):=Nat.sub_mul amount fin (M-f);have h2:fin*(M-f)+fin*f=fin*M:=by
    rw [← Nat.mul_add,Nat.sub_add_cancel hf]
  cases hceil2 with
  | inl h0=>omega
  | inr h0=>omega
lemma q121 {fin amount f M:ℕ} (hf:f ≤ M) (hle:fin ≤ amount) (hfin100:fin*M ≤ amount*(M-f)):fin*f ≤ (amount-fin)*(M-f):=by
  have hexp:(amount-fin)*(M-f)=amount*(M-f)-fin*(M-f):=Nat.sub_mul amount fin (M-f);have h2:fin*(M-f)+fin*f=fin*M:=by
    rw [← Nat.mul_add,Nat.sub_add_cancel hf]
  omega
lemma q132 {E D:Bool} {amount:U64} {fee_rate:U16}
    {L P T N:U128} {fin fout:U64}
    {s:math.swap_math.SwapStepComputation} {Cval:ℕ}
    (hbetween:if D then T.val ≤ N.val∧N.val ≤ P.val else P.val ≤ N.val∧N.val ≤ T.val)
    (hfin:if D=E then DA L.val (max P.val N.val) (min P.val N.val) E fin.val else DB L.val (max P.val N.val) (min P.val N.val) E fin.val)
    (hfout:if D=E then DB L.val (max P.val N.val) (min P.val N.val) (!E) fout.val else DA L.val (max P.val N.val) (min P.val N.val) (!E) fout.val)
    (htail:TailPost E fin fout amount fee_rate N T s)
    (hfinC:E=true → fin.val ≤ Cval∧Cval*1000000 ≤ amount.val*(1000000-fee_rate.val)):(if D then T.val ≤ s.next_price.val∧s.next_price.val ≤ P.val else P.val ≤ s.next_price.val∧s.next_price.val ≤ T.val)∧(if D then
      L.val*(max P.val s.next_price.val-min P.val s.next_price.val) *
          2^64 ≤ s.amount_in.val*max P.val s.next_price.val *
            min P.val s.next_price.val∧s.amount_out.val*2^64 ≤ L.val*(max P.val s.next_price.val-min P.val s.next_price.val)
    else
      L.val*(max P.val s.next_price.val-min P.val s.next_price.val) ≤ s.amount_in.val*2^64∧s.amount_out.val*max P.val s.next_price.val *
            min P.val s.next_price.val ≤ L.val*(max P.val s.next_price.val-min P.val s.next_price.val) *
            2^64)∧(if E then s.amount_in.val+s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val)∧s.amount_in.val*fee_rate.val ≤ s.fee_amount.val*(1000000-fee_rate.val):=by
  obtain ⟨hnext,hEtrue,hEfalse,hfeesub,hfeeceil⟩:=htail;rw [hnext];have hf:fee_rate.val ≤ 1000000:=by
    have:fee_rate.val < 65536:=by scalar_tac
    omega
  cases E with
  | true =>
    obtain ⟨hin,hout⟩:=hEtrue rfl;obtain ⟨hfinle,hCle⟩:=hfinC rfl;have hfin100:fin.val*1000000 ≤ amount.val*(1000000-fee_rate.val):=by
      have h1:fin.val*1000000 ≤ Cval*1000000:=Nat.mul_le_mul_right _ hfinle;exact le_trans h1 hCle
    have hfee:fin.val+s.fee_amount.val ≤ amount.val∧fin.val*fee_rate.val ≤ s.fee_amount.val*(1000000-fee_rate.val):=by
      by_cases hNT:N=T
      · have hceil:=hfeeceil (by simp [hNT])
        rw [hin] at hceil;exact ⟨q94 (by norm_num) hf hfin100 hceil.1 hceil.2,hceil.1⟩
      · have hsub:=hfeesub ⟨rfl,hNT⟩
        constructor
        · omega
        · rw [hsub.1]
          exact q121 hf hsub.2 hfin100
    refine ⟨hbetween,?_,by simp [hin,hfee.1],by rw [hin];exact hfee.2⟩
    cases D with
    | true =>
      simp only [if_true] at hfin hfout ⊢;rw [hin,hout];simp only [Bool.not_true,if_true,if_false] at hfin hfout;obtain ⟨-,hfin1,-⟩:=hfin;obtain ⟨hout1,-⟩:=hfout
      constructor
      · have h2:=hfin1;ring_nf at h2 ⊢;exact h2
      · exact hout1
    | false =>
      simp only [reduceCtorEq,if_false] at hfin hfout ⊢;rw [hin,hout];simp only [Bool.not_true,if_true,if_false] at hfin hfout;obtain ⟨hfin1,-⟩:=hfin;obtain ⟨-,hout1,-⟩:=hfout
      constructor
      · exact hfin1
      · rw [mul_assoc];exact hout1
  | false =>
    obtain ⟨hin,houtle,houtamt⟩:=hEfalse rfl;have hceil:=hfeeceil (by simp)
    rw [hin] at hceil
    refine ⟨hbetween,?_,by simp [houtamt],by rw [hin];exact hceil.1⟩
    cases D with
    | true =>
      simp only [if_true] at hfin hfout ⊢;rw [hin];simp only [Bool.not_false,if_false,if_true] at hfin hfout;obtain ⟨hfin1,-⟩:=hfin;obtain ⟨-,hfout1,-⟩:=hfout
      constructor
      · have h2:=hfout1;ring_nf at h2 ⊢;exact h2
      · have h1:s.amount_out.val*2^64 ≤ fin.val*2^64:=Nat.mul_le_mul_right _ houtle
        exact le_trans h1 hfin1
    | false =>
      simp only [reduceCtorEq,if_false] at hfin hfout ⊢;rw [hin];simp only [Bool.not_false,if_false,if_true] at hfin hfout;obtain ⟨-,hfin1,-⟩:=hfin;obtain ⟨hfout1,-⟩:=hfout
      constructor
      · exact hfout1
      · have h1:s.amount_out.val *
            (max P.val N.val*min P.val N.val) ≤ fin.val*(max P.val N.val*min P.val N.val):=Nat.mul_le_mul_right _ houtle
        rw [mul_assoc];exact le_trans h1 hfin1
lemma q34 {E D:Bool} {P T N L:U128} {adu:Amt} {fin:U64} (hfix:q138 E D P T L adu) (hcont:(adu=.Valid fin∧N=T)∨math.swap_math.get_amount_fixed_delta P N L E D=ok (.Ok fin)):if D=E then DA L.val (max P.val N.val) (min P.val N.val) E fin.val
    else DB L.val (max P.val N.val) (min P.val N.val) E fin.val:=by
  cases hcont with
  | inl h1 =>
    obtain ⟨h1,rfl⟩:=h1;rw [h1] at hfix;exact hfix
  | inr h1 =>
    exact q31 h1
lemma q68 {P L:U128} {amt:U64} {E D:Bool} {N:U128} (hP:4295048016 ≤ P.val∧P.val ≤ 79226673515401279992447579055) (h:math.token_math.get_next_sqrt_price P L amt E D=ok (.Ok N)):(if E=D then
      4295048016 ≤ N.val∧N.val ≤ 79226673515401279992447579055∧(if E then N.val ≤ P.val∧L.val*(P.val-N.val)*2^64 ≤ amt.val*(P.val*N.val) else P.val ≤ N.val∧amt.val*(P.val*N.val) ≤ L.val*(N.val-P.val)*2^64∧((amt.val=0∧N.val=P.val)∨(N.val-1)*(L.val*2^64-amt.val*P.val) < L.val*P.val*2^64∧amt.val*P.val < L.val*2^64))
    else
      (if E then P.val ≤ N.val∧L.val*(N.val-P.val) ≤ amt.val*2^64∧amt.val*2^64 < L.val*(N.val-P.val)+L.val else N.val ≤ P.val∧amt.val*2^64 ≤ L.val*(P.val-N.val)∧(P.val-N.val=0∨(P.val-N.val-1)*L.val < amt.val*2^64))):=by
  unfold math.token_math.get_next_sqrt_price at h
  by_cases hED:E=D
  · rw [if_pos hED] at h ⊢
    exact q120 hP h N rfl
  · rw [if_neg hED] at h ⊢
    exact (q116 h N rfl).2
lemma q152 {C v a b:ℕ} (h:C < v) (ha:0 < a) (h2:v=0∨(v-1)*a < b):C*a < b:=by
  cases h2 with
  | inl h0=>omega
  | inr h0 =>
    have h1:C*a ≤ (v-1)*a:=Nat.mul_le_mul_right a (by omega)
    omega
lemma q155 {C v a b:ℕ} (h:C < v) (ha:0 < a) (h1:v*a ≤ b):C*a < b:=by
  have h2:C*a < v*a:=(Nat.mul_lt_mul_right ha).mpr h;omega
lemma q153 {C a b:ℕ} (hC:C ≤ 2^64-1) (h:(2^64-1)*a < b):C*a < b:=by
  have h1:C*a ≤ (2^64-1)*a:=Nat.mul_le_mul_right a hC;omega
lemma q134 {E D:Bool} {P T L:U128} {adu:Amt} {Cval:ℕ} (hdir:if D then T.val ≤ P.val else P.val ≤ T.val) (hfix:q138 E D P T L adu) (hnot:¬∃v,adu=.Valid v∧v.val ≤ Cval) (hCval:Cval ≤ 2^64-1):if E=true∧D=true then
      Cval*(P.val*T.val) < L.val*(P.val-T.val)*2^64
    else if E=true∧D=false then
      Cval*2^64 < L.val*(T.val-P.val)
    else if E=false∧D=true then
      Cval*2^64 < L.val*(P.val-T.val)
    else
      Cval*(T.val*P.val) < L.val*(T.val-P.val)*2^64:=by
  have hgt:∀v,adu=.Valid v → Cval < v.val:=by
    intro v hv
    by_contra hcon
    apply hnot
    exact ⟨v,hv,by omega⟩
  cases E with
  | true =>
    cases D with
    | true =>
      simp only [if_true] at hdir;rw [if_pos ⟨rfl,rfl⟩];have hmax:max P.val T.val=P.val:=by omega
      have hmin:min P.val T.val=T.val:=by omega
      cases adu with
      | Valid v =>
        simp only [q138,if_true] at hfix;simp only [DA,if_true] at hfix;rw [hmax,hmin] at hfix;have hv:=hgt v rfl;obtain ⟨hlo,-,h2⟩:=hfix;exact q152 hv (Nat.mul_pos (by omega) hlo) h2
      | ExceedsMax e =>
        simp only [q138,if_true] at hfix;rw [hmax,hmin] at hfix;exact q153 hCval hfix
    | false =>
      simp only [reduceCtorEq,if_false] at hdir;rw [if_neg (by simp),if_pos ⟨rfl,rfl⟩]
      have hmax:max P.val T.val=T.val:=by omega
      have hmin:min P.val T.val=P.val:=by omega
      cases adu with
      | Valid v =>
        simp only [q138,reduceCtorEq,if_false] at hfix;simp only [DB,if_true] at hfix;rw [hmax,hmin] at hfix;have hv:=hgt v rfl;obtain ⟨-,h2⟩:=hfix;exact q152 hv (by positivity) h2
      | ExceedsMax e =>
        simp only [q138,reduceCtorEq,if_false] at hfix;rw [hmax,hmin] at hfix;exact q153 hCval hfix
  | false =>
    cases D with
    | true =>
      simp only [if_true] at hdir;rw [if_neg (by simp),if_neg (by simp),if_pos ⟨rfl,rfl⟩]
      have hmax:max P.val T.val=P.val:=by omega
      have hmin:min P.val T.val=T.val:=by omega
      cases adu with
      | Valid v =>
        simp only [q138,reduceCtorEq,if_false] at hfix;simp only [DB,reduceCtorEq,if_false] at hfix;rw [hmax,hmin] at hfix;have hv:=hgt v rfl;obtain ⟨h1,-⟩:=hfix;exact q155 hv (by positivity) h1
      | ExceedsMax e =>
        simp only [q138,reduceCtorEq,if_false] at hfix;rw [hmax,hmin] at hfix;exact q153 hCval hfix
    | false =>
      simp only [reduceCtorEq,if_false] at hdir;rw [if_neg (by simp),if_neg (by simp),if_neg (by simp)]
      have hmax:max P.val T.val=T.val:=by omega
      have hmin:min P.val T.val=P.val:=by omega
      cases adu with
      | Valid v =>
        simp only [q138,if_true] at hfix;simp only [DA,reduceCtorEq,if_false] at hfix;rw [hmax,hmin] at hfix;have hv:=hgt v rfl;obtain ⟨hlo,h1,-⟩:=hfix;exact q155 hv (Nat.mul_pos (by omega) hlo) h1
      | ExceedsMax e =>
        simp only [q138,if_true] at hfix;rw [hmax,hmin] at hfix;exact q153 hCval hfix
lemma q101 {L P T N amt:ℕ} (hN:N < T) (hgt:amt*(P*T) < L*(P-T)*2^64) (hexact:L*(P-N)*2^64 ≤ amt*(P*N)):False:=by
  have h1:L*(P-T)*2^64 ≤ L*(P-N)*2^64:=by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left L (by omega)
  have h2:amt*(P*N) ≤ amt*(P*T):=Nat.mul_le_mul_left amt (Nat.mul_le_mul_left P (by omega))
  omega
lemma q103 {L P T N amt:ℕ} (hcon:T < N) (hgt:amt*2^64 < L*(T-P)) (hexact:L*(N-P) ≤ amt*2^64):False:=by
  have h1:L*(T-P) ≤ L*(N-P):=Nat.mul_le_mul_left L (by omega)
  omega
lemma q113 {L P T N amt:ℕ} (hdir:T ≤ P) (hcon:N < T) (hgt:amt*2^64 < L*(P-T)) (hstep:P-N=0∨(P-N-1)*L < amt*2^64):False:=by
  cases hstep with
  | inl h0=>omega
  | inr h0 =>
    have h1:(P-T)*L ≤ (P-N-1)*L:=Nat.mul_le_mul_right L (by omega)
    have h2:L*(P-T)=(P-T)*L:=Nat.mul_comm _ _;omega
lemma q107 {L P T N amt:ℕ} (hP:0 < P) (hdir:P ≤ T) (hcon:T < N) (hgt:amt*(T*P) < L*(T-P)*2^64) (hstep:(N-1)*(L*2^64-amt*P) < L*P*2^64) (hlt:amt*P < L*2^64):False:=by
  have hN1:0 < N-1:=by omega
  have h1:T*((N-1)*(L*2^64-amt*P)) < T*(L*P*2^64):=(Nat.mul_lt_mul_left (by omega:0 < T)).mpr hstep
  have h2:(N-1)*(amt*(T*P)) < (N-1)*(L*(T-P)*2^64):=(Nat.mul_lt_mul_left hN1).mpr hgt
  zify [hlt,hdir,show 1 ≤ N by omega,show amt*P ≤ L*2^64 from le_of_lt hlt] at h1 h2
  ring_nf at h1 h2
  nlinarith [h1,h2,mul_nonneg (mul_nonneg (show (0:ℤ) ≤ P by omega) (show (0:ℤ) ≤ (N-T-1:ℤ) by omega)) (show (0:ℤ) ≤ L*2^64 by positivity)]
lemma q44 {E D:Bool} {P T L:U128} {amt:U64} {N:U128} (hdir:if D then T.val ≤ P.val else P.val ≤ T.val) (hP:4295048016 ≤ P.val∧P.val ≤ 79226673515401279992447579055) (hN:math.token_math.get_next_sqrt_price P L amt E D=ok (.Ok N)) (hgt:if E=true∧D=true then
        amt.val*(P.val*T.val) < L.val*(P.val-T.val)*2^64
      else if E=true∧D=false then
        amt.val*2^64 < L.val*(T.val-P.val)
      else if E=false∧D=true then
        amt.val*2^64 < L.val*(P.val-T.val)
      else
        amt.val*(T.val*P.val) < L.val*(T.val-P.val)*2^64):if D then T.val ≤ N.val∧N.val ≤ P.val
    else P.val ≤ N.val∧N.val ≤ T.val:=by
  have hnext:=q68 hP hN
  cases E with
  | true =>
    cases D with
    | true =>
      simp only [if_true] at hdir ⊢;rw [if_pos ⟨rfl,rfl⟩] at hgt;simp only [if_true] at hnext;obtain ⟨-,-,hNP,hexact⟩:=hnext
      refine ⟨?_,hNP⟩
      by_contra hcon
      push Not at hcon
      exact q101 hcon hgt hexact
    | false =>
      simp only [reduceCtorEq,if_false] at hdir ⊢;rw [if_neg (by simp),if_pos ⟨rfl,rfl⟩] at hgt
      simp only [reduceCtorEq,if_false] at hnext;obtain ⟨hNP,hexact,-⟩:=hnext
      refine ⟨hNP,?_⟩
      by_contra hcon
      push Not at hcon
      exact q103 hcon hgt hexact
  | false =>
    cases D with
    | true =>
      simp only [if_true] at hdir ⊢;rw [if_neg (by simp),if_neg (by simp),if_pos ⟨rfl,rfl⟩] at hgt
      simp only [reduceCtorEq,if_false] at hnext;obtain ⟨hNP,-,hstep⟩:=hnext
      refine ⟨?_,hNP⟩
      by_contra hcon
      push Not at hcon
      exact q113 hdir hcon hgt hstep
    | false =>
      simp only [reduceCtorEq,if_false] at hdir ⊢;rw [if_neg (by simp),if_neg (by simp),if_neg (by simp)] at hgt
      simp only [if_true] at hnext;obtain ⟨-,-,hNP,-,hstep⟩:=hnext
      refine ⟨hNP,?_⟩
      by_contra hcon
      push Not at hcon
      cases hstep with
      | inl h0 =>
        obtain ⟨-,hNP2⟩:=h0;omega
      | inr hstep =>
        obtain ⟨hstep,hlt⟩:=hstep;exact q107 (by omega) hdir hcon hgt hstep hlt
lemma q123 (amount:U64) (fee_rate:U16) (L P T:U128) (E D:Bool) (s:math.swap_math.SwapStepComputation) (hP:4295048016 ≤ P.val∧P.val ≤ 79226673515401279992447579055) (hT:4295048016 ≤ T.val∧T.val ≤ 79226673515401279992447579055) (hdir:if D then T.val ≤ P.val else P.val ≤ T.val) (h:math.swap_math.compute_swap amount fee_rate L P T E D=ok (.Ok s)):let lo:=min P.val s.next_price.val
    let hi:=max P.val s.next_price.val
    (if D then T.val ≤ s.next_price.val∧s.next_price.val ≤ P.val else P.val ≤ s.next_price.val∧s.next_price.val ≤ T.val)∧(if D then
      L.val*(hi-lo)*2^64 ≤ s.amount_in.val*hi*lo∧s.amount_out.val*2^64 ≤ L.val*(hi-lo)
    else
      L.val*(hi-lo) ≤ s.amount_in.val*2^64∧s.amount_out.val*hi*lo ≤ L.val*(hi-lo)*2^64)∧(if E then s.amount_in.val+s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val)∧s.amount_in.val*fee_rate.val ≤ s.fee_amount.val*(1000000-fee_rate.val):=by
  unfold math.swap_math.compute_swap at h;obtain ⟨r0,hadu,h⟩:=q89 h
  cases r0 with
  | Err e =>
    simp only [branch,bind_ok] at h;simp [from_residual] at h
  | Ok adu =>
    simp only [branch,bind_ok] at h;have hfix:=q52 hadu
    by_cases hE:E=true
    · subst hE
      rw [if_pos (rfl:((true:Bool)=true))] at h;obtain ⟨i,hi,h⟩:=q89 h;obtain ⟨i1,hi1,h⟩:=q89 h;obtain ⟨i2,hi2,h⟩:=q89 h;have hi':i.val=amount.val:=q108 hi;have hi1':i1.val=fee_rate.val:=q109 hi1;have hi2':i2.val=1000000-fee_rate.val:=by
        have hsub:=q146 hi2;simp [math.token_math.FEE_RATE_MUL_VALUE] at hsub;have hf:fee_rate.val < 65536:=by scalar_tac
        omega
      obtain ⟨r1,hval1,h⟩:=q89 h
      cases r1 with
      | Err e =>
        simp only [branch,bind_ok] at h;simp [from_residual] at h
      | Ok val1 =>
        simp only [branch,bind_ok] at h;have hCspec:=q7 hval1 val1 rfl;simp only [reduceCtorEq,if_false] at hCspec;obtain ⟨r2,hC,h⟩:=q89 h
        cases r2 with
        | Err e =>
          simp only [branch,bind_ok] at h;simp only [from_residual] at h;obtain ⟨v,hv,h⟩:=q89 h;simp at h
        | Ok C =>
          simp only [branch,bind_ok] at h;have hC':C.val=val1.val:=(try_from128_64' hC).1 C rfl;have hCle:C.val*1000000 ≤ amount.val*(1000000-fee_rate.val):=by
            have h1:=hCspec.2.1;rw [hi',hi2',← hC'] at h1;simpa [math.token_math.FEE_RATE_MUL_VALUE] using h1
          obtain ⟨b,hb,h⟩:=q89 h
          by_cases hnot:∃v,adu=.Valid v∧v.val ≤ C.val
          · obtain ⟨v0,hadu_eq,hv0⟩:=hnot
            have hb':b=true:=by
              unfold math.token_math.AmountDeltaU64.lte at hb;rw [hadu_eq] at hb;simp only [ok.injEq] at hb;rw [← hb];simp [hv0]
            rw [hb',if_pos (rfl:((true:Bool)=true))] at h;obtain ⟨fin,fout,hfout,hfincont,htail⟩:=q82 (E:=true) (D:=D) (adu:=adu) (P:=P) (N:=T) (T:=T) (L:=L) (amount:=amount) (fee_rate:=fee_rate) (by unfold q129 swapTail feeCeil;simp only [Bool.false_eq_true,if_true,if_false,eq_self_iff_true] at h ⊢;exact h)
            have hfin:=q34 hfix hfincont;have hfinle:fin.val ≤ C.val:=by
              cases hfincont with
              | inl h1 =>
                obtain ⟨h1,-⟩:=h1;rw [hadu_eq] at h1
                injection h1 with h1
                subst h1;exact hv0
              | inr h1 =>
                have hfin':=q31 h1;rw [hadu_eq] at hfix
                cases D with
                | true =>
                  simp only [if_true] at hfin' hfix hdir;simp only [q138,DA,if_true] at hfin' hfix;obtain ⟨-,hfin1,hfin2⟩:=hfin';obtain ⟨-,hv01,-⟩:=hfix;have hmax:max P.val T.val=P.val:=by omega
                  have hmin:min P.val T.val=T.val:=by omega
                  rw [hmax,hmin] at hv01 hfin1 hfin2;exact q56 (Nat.mul_pos (by omega) (by omega)) (by have h2:v0.val*(P.val*T.val) ≤ C.val*(P.val*T.val):=Nat.mul_le_mul_right (P.val*T.val) hv0;exact le_trans hv01 h2) ⟨hfin1,hfin2⟩
                | false =>
                  simp only [reduceCtorEq,if_false] at hfin' hfix hdir;simp only [q138,DB,if_true] at hfin' hfix;obtain ⟨hfin1,hfin2⟩:=hfin';obtain ⟨hv01,-⟩:=hfix;have hmax:max P.val T.val=T.val:=by omega
                  have hmin:min P.val T.val=P.val:=by omega
                  rw [hmax,hmin] at hv01 hfin1 hfin2;exact q56 (by norm_num) (by have h2:v0.val*2^64 ≤ C.val*2^64:=Nat.mul_le_mul_right (2^64) hv0;exact le_trans hv01 h2) ⟨hfin1,hfin2⟩
            exact q132 (N:=T) (Cval:=C.val)
              (by cases D <;> simp only [if_true,if_false,reduceCtorEq] at hdir ⊢ <;> omega)
              hfin (q24 hfout) htail
              (fun _=>⟨hfinle,hCle⟩)
          · have hb':b=false:=by
              unfold math.token_math.AmountDeltaU64.lte at hb
              cases adu with
              | Valid v =>
                simp only [ok.injEq] at hb;rw [← hb];have hnv:¬v.val ≤ C.val:=fun hcon=>hnot ⟨v,rfl,hcon⟩;simp [hnv]
              | ExceedsMax e =>
                simpa using hb
            rw [hb',if_neg (by simp:¬((false:Bool)=true))] at h
            obtain ⟨rN,hN,h⟩:=q89 h
            cases rN with
            | Err e =>
              simp only [branch,bind_ok] at h;simp [from_residual] at h
            | Ok N =>
              simp only [branch,bind_ok] at h;obtain ⟨fin,fout,hfout,hfincont,htail⟩:=q82 (E:=true) (D:=D) (adu:=adu) (P:=P) (N:=N) (T:=T) (L:=L) (amount:=amount) (fee_rate:=fee_rate) (by unfold q129 swapTail feeCeil;simp only [Bool.false_eq_true,if_true,if_false,eq_self_iff_true] at h ⊢;exact h)
              have hfin:=q34 hfix hfincont;have hCval:C.val ≤ 2^64-1:=by
                have hlt:C.val < 2^64:=by scalar_tac
                omega
              have hbetween:=q44 hdir hP hN
                (q134 hdir hfix hnot hCval)
              have hfinle:fin.val ≤ C.val:=by
                have hnext:=q68 hP hN
                cases D with
                | true =>
                  simp only [if_true] at hfin hbetween hnext;simp only [DA,if_true] at hfin;obtain ⟨-,hfin1,hfin2⟩:=hfin;obtain ⟨-,-,-,hexact⟩:=hnext;have hmax:max P.val N.val=P.val:=by omega
                  have hmin:min P.val N.val=N.val:=by omega
                  rw [hmax,hmin] at hfin1 hfin2;exact q56 (Nat.mul_pos (by omega) (by omega)) hexact
                    ⟨hfin1,hfin2⟩
                | false =>
                  simp only [reduceCtorEq,if_false] at hfin hbetween hnext;simp only [DB,if_true] at hfin;obtain ⟨hfin1,hfin2⟩:=hfin;obtain ⟨-,hexact,-⟩:=hnext;have hmax:max P.val N.val=N.val:=by omega
                  have hmin:min P.val N.val=P.val:=by omega
                  rw [hmax,hmin] at hfin1 hfin2;exact q56 (by norm_num) hexact
                    ⟨hfin1,hfin2⟩
              exact q132 (N:=N) (Cval:=C.val) hbetween hfin
                (q24 hfout) htail (fun _=>⟨hfinle,hCle⟩)
    · have hEf:E=false:=by
        cases E with | false=>rfl | true=>exact absurd rfl hE
      subst hEf;rw [if_neg (by simp:¬((false:Bool)=true))] at h
      obtain ⟨b,hb,h⟩:=q89 h
      by_cases hnot:∃v,adu=.Valid v∧v.val ≤ amount.val
      · obtain ⟨v0,hadu_eq,hv0⟩:=hnot
        have hb':b=true:=by
          unfold math.token_math.AmountDeltaU64.lte at hb;rw [hadu_eq] at hb;simp only [ok.injEq] at hb;rw [← hb];simp [hv0]
        rw [hb',if_pos (rfl:((true:Bool)=true))] at h;obtain ⟨fin,fout,hfout,hfincont,htail⟩:=q82 (E:=false) (D:=D) (adu:=adu) (P:=P) (N:=T) (T:=T) (L:=L) (amount:=amount) (fee_rate:=fee_rate) (by unfold q129 swapTail feeCeil;simp only [Bool.false_eq_true,if_true,if_false,eq_self_iff_true] at h ⊢;exact h)
        have hfin:=q34 hfix hfincont;exact q132 (N:=T) (Cval:=amount.val)
          (by cases D <;> simp only [if_true,if_false,reduceCtorEq] at hdir ⊢ <;> omega)
          hfin (q24 hfout) htail
          (fun hcon=>by simp at hcon)
      · have hb':b=false:=by
          unfold math.token_math.AmountDeltaU64.lte at hb
          cases adu with
          | Valid v =>
            simp only [ok.injEq] at hb;rw [← hb];have hnv:¬v.val ≤ amount.val:=fun hcon=>hnot ⟨v,rfl,hcon⟩;simp [hnv]
          | ExceedsMax e =>
            simpa using hb
        rw [hb',if_neg (by simp:¬((false:Bool)=true))] at h
        obtain ⟨rN,hN,h⟩:=q89 h
        cases rN with
        | Err e =>
          simp only [branch,bind_ok] at h;simp [from_residual] at h
        | Ok N =>
          simp only [branch,bind_ok] at h;obtain ⟨fin,fout,hfout,hfincont,htail⟩:=q82 (E:=false) (D:=D) (adu:=adu) (P:=P) (N:=N) (T:=T) (L:=L) (amount:=amount) (fee_rate:=fee_rate) (by unfold q129 swapTail feeCeil;simp only [Bool.false_eq_true,if_true,if_false,eq_self_iff_true] at h ⊢;exact h)
          have hfin:=q34 hfix hfincont;have hCval:amount.val ≤ 2^64-1:=by
            have hlt:amount.val < 2^64:=by scalar_tac
            omega
          have hbetween:=q44 hdir hP hN
            (q134 hdir hfix hnot hCval)
          exact q132 (N:=N) (Cval:=amount.val) hbetween hfin
            (q24 hfout) htail
            (fun hcon=>by simp at hcon)
end B030
theorem orca_whirlpool_math.math.swap_math.compute_swap_rounds_for_pool
    (amount : Aeneas.Std.U64) (fee_rate : Aeneas.Std.U16)
    (liquidity price target : Aeneas.Std.U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation)
    (hprice : 4295048016 ≤ price.val ∧ price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧ target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate liquidity price target
      exact_in a_to_b = Aeneas.Std.Result.ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) := B030.q123 amount fee_rate liquidity price target exact_in a_to_b s hprice htarget hdir h