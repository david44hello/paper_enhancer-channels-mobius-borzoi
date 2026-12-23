# Cryptographic Timestamp Proof — paper_enhancer-channels-mobius-borzoi (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_enhancer-channels-mobius-borzoi (v2)`
- **Proof Package Generated:** `2026-12-23 12:50:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `188e9dc6559819ddd1501c89113826012f2cef5f97ea6171a68419fe909bc0f5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:50:18 UTC** (signed by DigiCert, serial `0xBFCA7D4461A11BD64C2EA26569FFE1AE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `enhancer_channels_mobius_borzoi_v2.pdf` | 1,079,965 | `6a49512b77ea75cbbf83f91c7125f9b907cccd2d126de239c2efb2ffa008b446` |
| `enhancer_channels_mobius_borzoi_v2_source.zip` | 158,784 | `e2b34f95028e3012807a31f48c548a3e1928fe1f3d146990b794797b5cbfcb7e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `188e9dc6559819ddd1501c89113826012f2cef5f97ea6171a68419fe909bc0f5`) at **`2026-12-23 12:50:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `enhancer_channels_mobius_borzoi_v2.pdf.tsr` certifies `enhancer_channels_mobius_borzoi_v2.pdf` (SHA-256 `6a49512b77ea75cbbf83f91c7125f9b907cccd2d126de239c2efb2ffa008b446`) at **`2026-12-23 12:50:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `188e9dc6559819ddd1501c89113826012f2cef5f97ea6171a68419fe909bc0f5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `enhancer_channels_mobius_borzoi_v2.pdf.ots` certifies `enhancer_channels_mobius_borzoi_v2.pdf` (SHA-256 `6a49512b77ea75cbbf83f91c7125f9b907cccd2d126de239c2efb2ffa008b446`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25454811
- **GitHub:** https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25454811`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_enhancer-channels-mobius-borzoi`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `enhancer_channels_mobius_borzoi_v2.pdf` and `enhancer_channels_mobius_borzoi_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
