import Solanalib.Runtime.Transaction

namespace B028
open Solanalib.Runtime

theorem slice_enc {bs E : Bytes} (_hE : E.length ≤ bs.length) {o n : Nat} (h : o + n ≤ E.length) :
    slice (writeAt bs 0 E) o n = slice E o n := by
  simp only [writeAt, List.take_zero, List.nil_append, Nat.zero_add]
  exact slice_append_left h

theorem decode_advance (account : Account) (authority next : Pubkey) (lps : UInt64)
    (hown : (account.owner != Ids.systemProgram) = false) (hsz : 80 ≤ account.data.length) :
    decodeCurrentNonce (advanceNonceAccount account authority next lps) =
      some ⟨authority, next, lps.toNat⟩ := by
  have hE : (NonceData.encode ⟨authority, next, lps.toNat⟩).length = 80 := NonceData.encode_length _
  have ha := authority.length_eq
  have hn := next.length_eq
  have h4 : (u32le 1).length = 4 := by simp [u32le, leBytes]
  have h8 : (u64le lps.toNat).length = 8 := by simp [u64le, leBytes]
  unfold decodeCurrentNonce advanceNonceAccount
  simp only
  have hlen : (writeAt account.data 0 (NonceData.encode ⟨authority, next, lps.toNat⟩)).length = account.data.length :=
    length_writeAt (by rw [hE]; omega)
  rw [slice_enc (by rw [hE]; omega) (by rw [hE]; omega), slice_enc (by rw [hE]; omega) (by rw [hE]; omega),
    slice_enc (by rw [hE]; omega) (by rw [hE]; omega), slice_enc (by rw [hE]; omega) (by rw [hE]; omega),
    slice_enc (by rw [hE]; omega) (by rw [hE]; omega)]
  simp only [NonceData.encode]
  have s0 : slice (u32le 1 ++ u32le 1 ++ authority.bytes ++ next.bytes ++ u64le lps.toNat) 0 4 = u32le 1 := by
    simp only [List.append_assoc]; rw [slice_append_left (by omega)]
    have := @slice_all (u32le 1); rwa [h4] at this
  have s4 : slice (u32le 1 ++ u32le 1 ++ authority.bytes ++ next.bytes ++ u64le lps.toNat) 4 4 = u32le 1 := by
    simp only [List.append_assoc]; rw [slice_append_right (by omega), h4, slice_append_left (by omega)]
    show slice (u32le 1) 0 4 = _
    have := @slice_all (u32le 1); rwa [h4] at this
  have s8 : slice (u32le 1 ++ u32le 1 ++ authority.bytes ++ next.bytes ++ u64le lps.toNat) 8 32 = authority.bytes := by
    simp only [List.append_assoc]
    rw [slice_append_right (by omega), h4, slice_append_right (by omega), h4, slice_append_left (by omega)]
    show slice authority.bytes 0 32 = _
    have := @slice_all authority.bytes; rwa [ha] at this
  have s40 : slice (u32le 1 ++ u32le 1 ++ authority.bytes ++ next.bytes ++ u64le lps.toNat) 40 32 = next.bytes := by
    simp only [List.append_assoc]
    rw [slice_append_right (by omega), h4, slice_append_right (by omega), h4, slice_append_right (by omega), ha,
      slice_append_left (by omega)]
    show slice next.bytes 0 32 = _
    have := @slice_all next.bytes; rwa [hn] at this
  have s72 : slice (u32le 1 ++ u32le 1 ++ authority.bytes ++ next.bytes ++ u64le lps.toNat) 72 8 = u64le lps.toNat := by
    simp only [List.append_assoc]
    rw [slice_append_right (by omega), h4, slice_append_right (by omega), h4, slice_append_right (by omega), ha,
      slice_append_right (by omega), hn]
    show slice (u64le lps.toNat) 0 8 = _
    have := @slice_all (u64le lps.toNat); rwa [h8] at this
  have l1 : leNat (u32le 1) = 1 := leNat_leBytes_of_lt (by decide)
  have l8 : leNat (u64le lps.toNat) = lps.toNat := leNat_leBytes_of_lt (by have := lps.toNat_lt; simpa using this)
  have hlt : ¬ (writeAt account.data 0 (u32le 1 ++ u32le 1 ++ authority.bytes ++ next.bytes ++ u64le lps.toNat)).length < 80 := by
    simp only [NonceData.encode] at hlen; rw [hlen]; omega
  simp only [s0, s4, s8, s40, s72, l1, l8, Pubkey.ofBytes_bytes, hown, hlt, decide_false, bne_self_eq_false,
    Bool.or_false, Bool.false_or, Bool.false_eq_true, ite_false]

theorem facts {B : BankEnv} {accts : Accounts} {tx : Tx} {address : Pubkey} {advanced : Account}
    (valid : validateNonce B accts tx = .ok (some (address, advanced))) :
    ∃ account data, decodeCurrentNonce account = some data ∧
      data.durableNonce.bytes = tx.message.recentBlockhash ∧
      data.durableNonce ≠ nextDurableNonce B.prims.toCryptoPrimitives B.environmentBlockhash ∧
      advanced = advanceNonceAccount account data.authority
        (nextDurableNonce B.prims.toCryptoPrimitives B.environmentBlockhash) B.nextLamportsPerSignature := by
  unfold validateNonce at valid
  cases selected : checkNonceSelection B.prof B.isRecentBlockhash tx.message tx.nonce with
  | error error => simp [selected, Bind.bind, Except.bind] at valid
  | ok nonce =>
    cases nonce with
    | none => simp [selected, Bind.bind, Except.bind] at valid
    | some index =>
      simp only [selected, Bind.bind, Except.bind] at valid
      split at valid
      · cases valid
      · split at valid
        · cases valid
        · rename_i account haccount
          split at valid
          · cases valid
          · split at valid
            · cases valid
            · split at valid
              · cases valid
              · rename_i data hdata
                split at valid
                · cases valid
                · rename_i hbh
                  split at valid
                  · cases valid
                  · rename_i hnx
                    cases valid
                    refine ⟨account, data, hdata, ?_, ?_, rfl⟩
                    · simpa using hbh
                    · intro e; apply hnx; simp [e]

theorem decoded_owner {account : Account} {data : NonceData} (h : decodeCurrentNonce account = some data) :
    (account.owner != Ids.systemProgram) = false := by
  unfold decodeCurrentNonce at h
  split at h
  · cases h
  · rename_i hc; simp only [Bool.or_eq_true, not_or] at hc; simpa using hc.1.1.1

theorem main {B : BankEnv} {accts : Accounts}
    {tx : Tx} {address : Pubkey} {advanced : Account}
    (valid : validateNonce B accts tx = .ok (some (address, advanced))) :
    ∃ data, decodeCurrentNonce advanced = some data ∧ data.durableNonce.bytes ≠ tx.message.recentBlockhash := by
  obtain ⟨account, data, hdec, hbh, hnx, rfl⟩ := facts valid
  refine ⟨_, decode_advance account _ _ _ (decoded_owner hdec) (decodeCurrentNonce_size hdec), ?_⟩
  intro e
  apply hnx
  have h1 : data.durableNonce.bytes =
      (nextDurableNonce B.prims.toCryptoPrimitives B.environmentBlockhash).bytes := by rw [hbh, ← e]
  rw [← Pubkey.ofBytes_bytes data.durableNonce, h1, Pubkey.ofBytes_bytes]

end B028

namespace B028Var
open Solanalib.Runtime

theorem varA_replay_fails {B : BankEnv} {accts : Accounts}
    {tx : Tx} {address : Pubkey} {advanced : Account}
    (valid : validateNonce B accts tx = .ok (some (address, advanced))) :
    let accts' : Accounts := fun a => if a = address then some advanced else accts a
    validateNonce B accts' tx = .error .BlockhashNotFound ∨
    validateNonce B accts' tx = .error .AccountNotFound := by
  have hsel : ∃ index, checkNonceSelection B.prof B.isRecentBlockhash tx.message tx.nonce = .ok (some index) ∧
      tx.message.keys[index]? = some address := by
    have hv := valid
    unfold validateNonce at hv
    cases hc : checkNonceSelection B.prof B.isRecentBlockhash tx.message tx.nonce with
    | error e => simp [hc, Bind.bind, Except.bind] at hv
    | ok o =>
      cases o with
      | none => simp [hc, Bind.bind, Except.bind] at hv
      | some idx =>
        simp only [Bind.bind, Except.bind] at hv
        rw [hc] at hv
        dsimp only at hv
        split at hv
        · cases hv
        · rename_i key hkey
          split at hv
          · cases hv
          · split at hv
            · cases hv
            · split at hv
              · cases hv
              · split at hv
                · cases hv
                · split at hv
                  · cases hv
                  · split at hv
                    · cases hv
                    · cases hv; exact ⟨idx, rfl, hkey⟩
  obtain ⟨data, hdec, hne⟩ := B028.main valid
  obtain ⟨idx, hc, hkey⟩ := hsel
  intro accts'
  unfold validateNonce
  simp only [hc, Bind.bind, Except.bind, hkey]
  have ha : accts' address = some advanced := by simp [accts']
  rw [ha]
  by_cases hl : advanced.lamports = 0
  · right; simp [hl]
  · left
    simp only [hl, ite_false]
    by_cases hs : (B.strictNonceSizeCheck && advanced.data.length != 80) = true
    · simp [hs]
    · have hs' : (B.strictNonceSizeCheck && advanced.data.length != 80) = false := Bool.eq_false_iff.mpr hs
      simp only [hs', Bool.false_eq_true, ite_false, hdec]
      have hne' : (data.durableNonce.bytes != tx.message.recentBlockhash) = true := by simp [hne]
      simp [hne']

end B028Var

open Solanalib.Runtime in
theorem Solanalib.Runtime.validateNonce_advanced_rejects_same_blockhash {B : BankEnv} {accts : Accounts}
    {tx : Tx} {address : Pubkey} {advanced : Account}
    (valid : validateNonce B accts tx = .ok (some (address, advanced))) :
    ∃ data, decodeCurrentNonce advanced = some data ∧ data.durableNonce.bytes ≠ tx.message.recentBlockhash := by
  first
    | exact B028.main ..
    | (apply B028.main <;> assumption)
    | (intros; apply B028.main <;> assumption)
    | (intros; apply B028.main <;> first | assumption | omega | simp_all)
    | (with_reducible exact B028Var.varA_replay_fails ..)
    | ((with_reducible apply B028Var.varA_replay_fails) <;> assumption)
