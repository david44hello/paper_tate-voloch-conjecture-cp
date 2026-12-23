# Cryptographic Timestamp Proof — paper_tate-voloch-conjecture-cp (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tate-voloch-conjecture-cp (v2)`
- **Proof Package Generated:** `2026-12-23 11:37:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ef495e5c00acb1d68099ce4d0e22149eb286447d879dc19d0462c1d22b1118f1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:37:41 UTC** (signed by DigiCert, serial `0x77891E3D6692EAC0C1EB9BC54190075D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:37 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `tate_voloch_conjecture_cp_v2_frozen.pdf` | 538,816 | `e830778437b6c95a577da8bfef6bcee08dbbaddffd2964a2e40553323221efd0` |
| `tate_voloch_conjecture_cp_v2.tex` | 60,737 | `bc8837ec6125231d03c5d4ffdfb85f955b045249c8b1b912ef357adffe15a52a` |
| `tate_voloch_conjecture_cp_v2_source.zip` | 20,713 | `d60767a44544661f17363972b4a5175d6ce89646ab0afd11a35ddc66d811a5d1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ef495e5c00acb1d68099ce4d0e22149eb286447d879dc19d0462c1d22b1118f1`) at **`2026-12-23 11:37:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `tate_voloch_conjecture_cp_v2_frozen.pdf.tsr` certifies `tate_voloch_conjecture_cp_v2_frozen.pdf` (SHA-256 `e830778437b6c95a577da8bfef6bcee08dbbaddffd2964a2e40553323221efd0`) at **`2026-12-23 11:37:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ef495e5c00acb1d68099ce4d0e22149eb286447d879dc19d0462c1d22b1118f1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `tate_voloch_conjecture_cp_v2_frozen.pdf.ots` certifies `tate_voloch_conjecture_cp_v2_frozen.pdf` (SHA-256 `e830778437b6c95a577da8bfef6bcee08dbbaddffd2964a2e40553323221efd0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:37 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563315
- **GitHub:** https://github.com/david44hello/paper_tate-voloch-conjecture-cp/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563315`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_tate-voloch-conjecture-cp/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_tate-voloch-conjecture-cp`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `tate_voloch_conjecture_cp_v2_frozen.pdf` and `tate_voloch_conjecture_cp_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
